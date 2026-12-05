#!/usr/bin/env python3
"""Reproduce the full extracted-operation totality contract surface.

The JSON inventory supplies only theorem names, not propositions. Each proposition is reconstructed from the current generated definition's argument binders. Lean then checks that its certificate proves an unconditional normal return.
"""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
import sys

import check_core_source_coverage

NAME = re.compile(r"[A-Za-z_][A-Za-z_0-9.]*\Z")
DECLARATION = re.compile(r"^(?:@\[[^\]]*\]\s*)?def\s+([\w.]+)", re.M)
# Reviewed current transcript AD151/CTX227 model and distinct initial/message KDF domains; historical identity-only ideal models retain explicit width boundaries. The ratchet receive model evicts the oldest skipped keys instead of refusing gaps (owner-approved 2026-12-04).
IDEAL_MODEL_DIGEST = "d37ace06918adc0dcf5611c59515720f2cd04e3a215a6d55cba0e21173ed1496"


def check_models(proof_root: Path) -> None:
    """Pin the reviewed composition model plus Lean-port elaboration rewrites."""
    model_root = proof_root / "BeaconcryptCore/Model"
    digest = hashlib.sha256()
    for path in sorted(model_root.rglob("*.lean")):
        digest.update(
            str(path.relative_to(model_root)).encode()
            + b"\0"
            + path.read_bytes()
            + b"\0"
        )
    if digest.hexdigest() != IDEAL_MODEL_DIGEST:
        raise ValueError(
            "ideal PQXDH/ratchet model files changed from the agreed baseline"
        )


def declarations(source: str) -> dict[str, dict[str, str]]:
    matches = list(DECLARATION.finditer(source))
    result = {}
    for index, match in enumerate(matches):
        name = match[1]
        end = matches[index + 1].start() if index + 1 < len(matches) else len(source)
        block = source[match.end() : end].split("/--", 1)[0]
        if ":=" not in block:
            raise ValueError(f"missing body for {name}")
        header = block.split(":=", 1)[0]
        depth = 0
        colon = None
        for offset, character in enumerate(header):
            if character in "({[":
                depth += 1
            elif character in ")}]":
                depth -= 1
            elif character == ":" and depth == 0:
                colon = offset
                break
        if colon is None:
            raise ValueError(f"missing return type for {name}")
        binders, return_type = header[:colon].strip(), header[colon + 1 :].strip()
        monadic = bool(re.match(r"RustM(?:\s|$)", return_type))
        helper = bool(re.search(r"\.closure(?:_\d+)?\.Insts\.", name)) or bool(
            re.search(r"@\[rust_loop(?:_body)?\]", match[0])
        )
        kind = "helper" if helper else "operation" if monadic else "pure"
        arguments = []
        remaining = binders
        while remaining.strip():
            remaining = remaining.lstrip()
            opening = remaining[0]
            if opening not in "({":
                raise ValueError(f"unsupported binder for {name}: {remaining}")
            depth = 0
            for offset, character in enumerate(remaining):
                if character in "({[":
                    depth += 1
                elif character in ")}]":
                    depth -= 1
                    if depth == 0:
                        break
            else:
                raise ValueError(f"unclosed binder for {name}")
            group, remaining = remaining[1:offset], remaining[offset + 1 :]
            variables = group.split(":", 1)[0].split()
            for variable in variables:
                if not NAME.fullmatch(variable):
                    raise ValueError(f"unsupported binder name for {name}: {variable}")
                arguments.append(
                    f"({variable} := {variable})" if opening == "{" else variable
                )
        if name in result:
            raise ValueError(f"duplicate extracted definition: {name}")
        result[name] = {
            "kind": kind,
            "binders": binders,
            "arguments": " ".join(arguments),
        }
    # Generated files currently have no private or mutual declarations. A new
    # format must be reviewed, rather than silently narrowing the inventory.
    code = re.sub(r"/--.*?-/", "", source, flags=re.S)
    if len(re.findall(r"\bdef\s", code)) != len(matches):
        raise ValueError("unparsed generated definition; review the inventory parser")
    return result


def render(definitions: dict, certificates: dict) -> str:
    operations = {
        name
        for name, declaration in definitions.items()
        if declaration["kind"] == "operation"
    }
    if set(certificates) != operations:
        missing = sorted(operations - set(certificates))
        extra = sorted(set(certificates) - operations)
        raise ValueError(
            f"operation coverage differs: missing={missing}, extra={extra}"
        )
    imports = set()
    for name, certificate in certificates.items():
        if set(certificate) != {"module", "theorem", "form"}:
            raise ValueError(f"invalid certificate fields for {name}")
        if not NAME.fullmatch(certificate["module"]) or not NAME.fullmatch(
            certificate["theorem"]
        ):
            raise ValueError(f"invalid certificate name for {name}")
        if certificate["form"] not in {"exists", "equation"}:
            raise ValueError(f"invalid certificate form for {name}")
        imports.add(certificate["module"])
    lines = [f"import {module}" for module in sorted(imports)]
    lines += ["import Lean.Util.CollectAxioms", "import Lean.Elab.Command"]
    lines += [
        "",
        "/-! Generated by scripts/check_lean_panic_freedom.py. Every contract is reconstructed from the current extraction. -/",
        "",
        "open CoreModels Aeneas",
        "open Aeneas.Std hiding namespace core alloc",
        "open RustM beaconcrypt_core",
        "",
        "namespace BeaconcryptCore.PanicFreedom.API",
        "",
    ]
    for index, name in enumerate(sorted(operations)):
        declaration, certificate = definitions[name], certificates[name]
        # The output witness must not capture an extracted input or operation name.
        identifiers = set(
            re.findall(r"[A-Za-z_][A-Za-z_0-9]*", f'{name} {declaration["binders"]}')
        )
        result_name = "result"
        while result_name in identifiers:
            result_name += "_"
        lines += [
            f"-- Extracted operation: {name}",
            f'theorem operation_{index:03d} {declaration["binders"]} :',
            f'    ∃ {result_name}, {name} {declaration["arguments"]} = ok {result_name} := by',
        ]
        if certificate["form"] == "exists":
            lines += [f'  apply {certificate["theorem"]}']
        else:
            lines += [f'  exact ⟨_, {certificate["theorem"]}⟩']
        lines += [""]
    lines += [
        "-- Check transitive dependencies, including imported extraction/library definitions.",
        "run_cmd do",
        "  let allowed := [``propext, ``Classical.choice, ``Quot.sound]",
        "  for declaration in #[",
    ]
    for index, _ in enumerate(sorted(operations)):
        suffix = "," if index + 1 < len(operations) else ""
        lines.append(f"      ``operation_{index:03d}{suffix}")
    lines += [
        "    ] do",
        "    for dependency in ← Lean.collectAxioms declaration do",
        "      unless allowed.contains dependency do",
        '        throwError "panic-freedom certificate {declaration} has unapproved dependency {dependency}"',
        "",
        "end BeaconcryptCore.PanicFreedom.API",
        "",
    ]
    return "\n".join(lines)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--root", type=Path, default=Path(__file__).resolve().parents[1]
    )
    parser.add_argument(
        "--write",
        action="store_true",
        help="write the reconstructed Lean contract module",
    )
    parser.add_argument(
        "--list",
        action="store_true",
        help="list the extracted boundary without claiming coverage",
    )
    args = parser.parse_args()
    proof_root = args.root / "beaconcrypt-core/proofs/lean"
    check_core_source_coverage.check(args.root)
    check_models(proof_root)
    definitions = declarations(
        (proof_root / "BeaconcryptCore/Extraction/Funs.lean").read_text()
    )
    if args.list:
        for name, declaration in sorted(definitions.items()):
            print(f'{declaration["kind"]}\t{name}')
        return 0
    certificates = json.loads((proof_root / "panic-freedom.json").read_text())
    expected = render(definitions, certificates)
    target = proof_root / "BeaconcryptCore/PanicFreedom/API.lean"
    if args.write:
        target.write_text(expected)
    elif not target.exists() or target.read_text() != expected:
        raise ValueError(
            "panic-freedom API contracts differ; review and regenerate with --write"
        )
    print(
        f"Checked contract inventory for {len(certificates)} extracted operations; Lean compilation checks the certificates."
    )
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (ValueError, OSError) as error:
        sys.exit(f"Lean panic-freedom inventory failed: {error}")

#!/usr/bin/env bash
set -euo pipefail

repo_dir="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$repo_dir"

lake build TernarySextic

if rg -n --glob '*.lean' '\bsorry\b|^\s*axiom\b|^\s*unsafe\b' TernarySextic; then
  echo "Unexpected placeholder or unsafe declaration in TernarySextic" >&2
  exit 1
fi

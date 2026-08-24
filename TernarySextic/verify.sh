#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT_DIR="$(cd "$SCRIPT_DIR/.." && pwd)"

exec "$ROOT_DIR/scripts/verify_formalization.sh" \
  --build-target TernarySextic \
  --proof-import TernarySextic.TernarySexticProof \
  --proof-file TernarySextic/TernarySexticProof.lean \
  --allow-native-decide-axioms \
  --theorem TernarySextic.ternarySextic_rankFive_no_spurious_socp

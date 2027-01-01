#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lean --version
lake build
lake env lean scripts/Audit.lean
lake env lean scripts/V3PublicEndpoints.lean
lake env lean scripts/V3DependencyAudit.lean

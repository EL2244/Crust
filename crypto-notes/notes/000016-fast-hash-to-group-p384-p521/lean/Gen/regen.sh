#!/bin/sh
# Rewrites the generated files of this folder.
set -e
cd "$(dirname "$0")"
for build in "384 portable" "521 portable" "384 ifma Lanes" "521 ifma Lanes" "384 portable Runs --runs" "521 portable Runs --runs"; do
  set -- $build
  python3 flatten.py $1 $2 $4 > p$1$3.c
  open=$(sed -n 's/^FASTP_STATIC [a-z0-9_]* \([a-z0-9_]*\)(.*}$/"\1"/p' p$1$3.c | paste -sd, - | sed 's/,/, /g')
  counted=; [ -z "$4" ] || counted="\"p$1_run_sqr\", \"p$1_pair_run_sqr\""
  cat > P$1$3.lean <<END
-- Written by regen.sh.
import TCB.ReadC
/-! # P-$1, $2: ${4:+the runs under }the maps as word functions (p$1$3.c has the digest $(sha256sum < p$1$3.c | cut -c1-16)) -/
namespace HashToGroup.C$1$3

c_unit code from "p$1$3.c"
  leave [$open]
  counted [$counted]

end HashToGroup.C$1$3
END
done
cat > Field.lean <<END
-- Written by regen.sh.
import TCB.ReadC
/-! # The field routines as word functions (portable.c and its headers have the digest $(cat ../../code/c/field/portable.c ../../code/c/field/helpers.h ../../code/c/field/routines.h | sha256sum | cut -c1-16)) -/
namespace HashToGroup.Field

c_unit code from "../../code/c/field/portable.c"
  leave []
  counted []

end HashToGroup.Field
END
python3 keys.py > Keys.lean
sh symbol.sh > SymbolText.lean
python3 counts.py > Counts.lean
cd ..
lake build Gen.P384 Gen.P521 Gen.P384Lanes Gen.P521Lanes Proof.Program.Sigs >&2
lake env lean --run PrintPrograms.lean > Gen/Programs.new && mv Gen/Programs.new Gen/Programs.lean

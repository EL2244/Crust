import CodeScan.CodeScan
import Validator.ValidatorParts.Validator
/-! The scan, run on theV. -/
run_cmd do
  ByteValidator.ScanKit.Scan.scan ``ByteValidator.theV
    [``ByteValidator.perm, ``ByteValidator.chi, ``ByteValidator.lin, ``ByteValidator.st, ``ByteValidator.mid, ``ByteValidator.RC, ``ByteValidator.RO, ``ByteValidator.H, ``ByteValidator.sponge, ``ByteValidator.chain, ``ByteValidator.St, ``ByteValidator.Log, ``ByteValidator.Ans, ``ByteValidator.chiV, ``ByteValidator.LV, ``ByteValidator.urc, ``ByteValidator.Coin, ``ByteValidator.Cfg, ``ByteValidator.xof, ``Standards.Fips202.KECCAK_p, ``Standards.Fips202.θ, ``Standards.Fips202.χ, ``Standards.Rfc9861.TurboSHAKE, ``Standards.Fips180.SHA256, ``Standards.Fips205.slh_verify]
    [``ByteValidator.SealLevels.pass, ``ByteValidator.Tables.keep]

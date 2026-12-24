import Run.Rfc3394Second
import Standards.Rfc5649Second

/-! The conventions are those of `Run.Rfc3394Second`. -/
namespace Run.Rfc5649Second
open Standards Standards.Rfc5649Second
open Run.Rfc3394Second (keyed value values bytes onValues)

def ops : List Op := List.map (fun ((name, f) : Op) => ("second." ++ name, f)) [
  ("AIV", fun | [.int (.ofNat m)] => if h : _ then some [bytes [AIV m h]] else some [.fail] | _ => none),
  ("check", fun
    | [.bytes a, .bytes p] => do
      let P ← values p
      match check (value 64 a) (← vector? P.length P) with | some m => some [.int m.val] | none => some [.fail]
    | _ => none),
  ("wrap-pad", fun
    | [.bytes k, .bytes Q] => if h : _ then keyed k fun K => [bytes (wrap K Q h)] else some [.fail]
    | _ => none),
  ("unwrap-pad", fun
    | [.bytes k, .bytes c] => onValues 1 1 k c fun K _ C h => [(unwrap K C h).elim .fail .bytes]
    | _ => none),
  ("id-wrap-pad", fun
    | [.int 128] => some (id_aes128_wrap_pad.map fun a : Nat => .int a)
    | [.int 192] => some (id_aes192_wrap_pad.map fun a : Nat => .int a)
    | [.int 256] => some (id_aes256_wrap_pad.map fun a : Nat => .int a)
    | _ => none)]

end Run.Rfc5649Second

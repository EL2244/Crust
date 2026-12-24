import Run.Rfc8554Second
import Standards.Rfc9858Second

/-! The operations of RFC 8554 on the tables of both documents, and the three hash functions. -/
namespace Run.Rfc9858Second
open Standards Standards.Rfc9858Second Rfc8554Second

def ops : List Op := List.map (fun (name, f) => ("second." ++ name, f)) <| [
  ("SHA-256/192", fun | [.bytes M] => if h : _ then one (SHA256_192 M h) else none | _ => none),
  ("SHAKE256/256", fun | [.bytes M] => one (SHAKE256_256 M) | _ => none),
  ("SHAKE256/192", fun | [.bytes M] => one (SHAKE256_192 M) | _ => none),
  ("verify", fun | [.bytes K, .bytes M, .bytes S] => flag (verify (2 ^ 61) K M S) | _ => none)] ++
  general ++ tabled (lmotsTable (2 ^ 61)) (lmsTable (2 ^ 61) ++ small)

end Run.Rfc9858Second

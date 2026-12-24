import PrunedLedger.CoinAveraging
/-! Memo privacy in parts; a sub-case is joined to the paired game. -/
namespace PrunedLedger.LedgerResults
open M Hide MemoHops Kem
variable (Q : M.Kem) (J : Nat → Nat → Nat)
/-- Games 1 to 3 for any program with G keys, n ciphertexts a key, and Dec. η bounds the summed chance, for one key,
that a uniform ss passes the tests made on other invalid ciphertexts. -/
theorem enc_memo_kem {N G n : Nat} (hN : 0 < N) (A : Prog G n) {s : List (Co G n)} (hs : ∀ c, (∀ m, c ≠ .own m) → c ∈ s)
    {εJ η εi εa : ℚ} (hJ : ∀ i, Ex N s (fun ω => prfR J N ((prog Q A ω 0).bad Q ω i)) ≤
      Ex N s (fun ω => prfI N ((prog Q A ω 0).bad Q ω i)) + εJ)
    (hη : ∀ i, Ex N s (fun ω => (((prog Q A ω 0).bad Q ω i).map fun x => avg N fun v => one (x.2 v)).sum) ≤ η)
    (h : ∀ x T, x :: T <:+ all G n →
      |Ex N s (fun ω => ind Q J N false (red Q J A ω T x)) - Ex N s fun ω => ind Q J N true (red Q J A ω T x)| ≤ εi ∧
      |Ex N s (fun ω => ano Q J N false fun k _ c => red Q J A ω T x k c (ω (.u x))) -
        Ex N s fun ω => ano Q J N true fun k _ c => red Q J A ω T x k c (ω (.u x))| ≤ εa) :
    |Ex N s (fun ω => one (real Q A ω)) - Ex N s fun ω => one (game Q J A ω fun _ => 2)| ≤
      G * (εJ + η) + G * n * (δ1 Q N + G * δ2 Q N + εi + εa) := by
  have a := step1 (Q := Q) (A := A) hN hs
  have b := (step2 (Q := Q) (J := J) (A := A) hN hs).trans (sum_le (c := εJ + η) fun i _ => by
    have := Ex_mono (N := N) s fun ω => prfI_le hN ((prog Q A ω 0).bad Q ω i); have := hJ i; have := hη i; linarith)
  have c := step3 hN hs _ ((List.nodup_finRange G).product (List.nodup_finRange n)) h
  rw [show modes (List.finRange G ×ˢ List.finRange n) = fun _ => 2 from funext fun x => if_pos (mem_all x)] at c
  simp only [List.length_product, List.length_finRange, abs_le] at *
  push_cast at *; constructor <;> linarith
/-- A uniform key (ovk, xk, ik, vr) used once a point: each masked value is a uniform word, at a cost of q/N. -/
theorem enc_memo_key {w q : Nat} (b) (p : R) (h : p.Wr (2 ^ w) q) :
    (p.idl b []).pr (2 ^ w) b (fun _ => none) ≤ (Pg.coin p.real).pr (2 ^ w) b (fun _ => none) + q / (2 ^ w : Nat) :=
  fresh (t := 0) p h (by omega) _ [] nofun le_rfl
/-- After Game 3 a closed entry is a filler and rcm is uniform (no Tell), at a cost of 4nq/N. -/
theorem enc_memo_filler {w n q : Nat} (b) (A : E) (h : A.Wr (2 ^ w) n q) :
    ((A.fill Q).idl b []).pr (2 ^ w) b (fun _ => none) ≤
      ((A.code Q true).idl b []).pr (2 ^ w) b (fun _ => none) + 4 * n * (q / (2 ^ w : Nat)) :=
  filler A n q 0 [] h (by omega) _ [] nofun le_rfl
/-- **Memos alone.** ovk and xk of U accounts, G honest keys, Dec on ciphertexts not issued, H uniform: against any program,
rcm and entry are a uniform word and a filler, and fields are uniform. δ is the spread. -/
theorem enc_memo_alone {U G w n q d : Nat} (A : (Fin G → Nat) → E2 G) {s : List (Co G 0)} (hs : ∀ c, (∀ m, c ≠ .own m) → c ∈ s)
    (wr : ∀ ke, (A ke).Wr (2 ^ w) n q d) (oc : ∀ ω, (world Q J A ω).Once U []) {δ εi εa : ℚ}
    (hδ : ∀ g c, avg (2 ^ w) (fun e => one (c = (Q.enc (Q.gen g).1 e).1)) ≤ δ)
    (h : ∀ b x T, x :: T <:+ List.finRange G ×ˢ List.range n →
      |Ex (2 ^ w) s (fun ω => ind' Q J (2 ^ w) b false (red' Q J b A ω T x)) -
        Ex (2 ^ w) s fun ω => ind' Q J (2 ^ w) b true (red' Q J b A ω T x)| ≤ εi ∧
      |Ex (2 ^ w) s (fun ω => ano' Q J (2 ^ w) b false fun k _ c => .coin (red' Q J b A ω T x k c)) -
        Ex (2 ^ w) s fun ω => ano' Q J (2 ^ w) b true fun k _ c => .coin (red' Q J b A ω T x k c)| ≤ εa) :
    |Ex (2 ^ w) s (fun ω => Ex (2 ^ w) (List.range (2 * U)) fun σ => (((world Q J A ω).code Q false).many σ).pr (2 ^ w) true fun _ => none) -
      Ex (2 ^ w) s fun ω => ((world Q J A ω).pure Q).pr (2 ^ w) true fun _ => none| ≤
      (8 * n + 2 * U) * (q / (2 ^ w : Nat)) + n * q * δ + G * n * (εi + εa + 2 * d * δ) := by
  have hN : 0 < 2 ^ w := by positivity
  have a := memo hs wr oc hδ (h true); have b := memo hs wr oc hδ (h false)
  have c : ∀ p : (Co G 0 → Nat) → Pg, Ex (2 ^ w) s (fun ω => (p ω).pr (2 ^ w) true fun _ => none) +
      Ex (2 ^ w) s (fun ω => (p ω).pr (2 ^ w) false fun _ => none) = 1 := fun p => by
    simp only [← Ex_add, Pg.sum hN, Ex_const hN]
  have c1 := c fun ω => (world Q J A ω).pure Q
  have c2 : Ex (2 ^ w) s (fun ω => Ex (2 ^ w) (List.range (2 * U)) fun σ => (((world Q J A ω).code Q false).many σ).pr (2 ^ w) true fun _ => none) +
      Ex (2 ^ w) s (fun ω => Ex (2 ^ w) (List.range (2 * U)) fun σ => (((world Q J A ω).code Q false).many σ).pr (2 ^ w) false fun _ => none) = 1 := by
    simp only [← Ex_add, Pg.sum hN, Ex_const hN]
  rw [abs_le]; constructor <;> linarith
/-- the code is Pay.note and Pay.entry of the delivery theorem -/
theorem enc_memo_code (H : Hash Nat) (a : Acct) (par) (y : Pay) (ψ pl k f u l i) (σ : Nat → Nat)
    (e : σ (2 * i) = a.ovk H par) :
    (((E.pay y i (G H 6 [y.ke]) (y.hr H) (y.fp H par) ψ pl k).code Q false).many σ).run H (y.ξ :: f :: u :: l) =
    (((k (y.note H par ψ).rcm (y.entry H Q a par (cmOf H (y.note H par ψ)) pl)).code Q false).many σ).run H l := by
  have d : ∀ j < 32, (64 * i + j) / 32 = 2 * i ∧ (64 * i + j) % 32 = j := by omega
  simp only [E.code, R.many, Pg.run, Nat.zero_xor, d 12 (by omega), d 21 (by omega), d 22 (by omega), e]; rfl
/-- the field is masked by the pad that record removes -/
theorem enc_memo_code_field (H : Hash Nat) (par A m k l i) (σ : Nat → Nat) : (((E.field i par A m k).code Q false).many σ).run H l =
    (((k ([0, 1, 2, 3].map fun n => m n ^^^ pad H 4 n [par, σ (2 * i + 1), A])).code Q false).many σ).run H l := by
  have d : (64 * i + 56) / 32 = 2 * i + 1 ∧ (64 * i + 56) % 32 = 24 := by omega
  simp only [E.code, R.many, Pg.run, d]; rfl
end PrunedLedger.LedgerResults

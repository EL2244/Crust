import PrunedLedger.MemoPrivacyParts
import PrunedLedger.MemoLedgerGame
import PrunedLedger.HidingCorollary
import PrunedLedger.DeliveryShareToys
/-! Memo privacy for closed payees and fillers, joined to the paired game -/
namespace PrunedLedger.LedgerResults
open Hide MemoHops
/-- The paired game in which rcm is hashed from ξ and the adversary gets entries, fields and Dec. Sub-case: no Tell,
no viewer, no exposed payee, credit without Scan; ovk, xk, ξ and KEM keys have coins of their own. -/
theorem enc_memo_closed {P : Rows} {S : Setup} (hP : P.Ok) (hS : S.Correct) (Q : M.Kem) (J : Nat → Nat → Nat)
    {U G w par m n q d Q' Z : Nat} (A : (Fin G → Nat) → AdvM U G) {s : List (Co G 0)} (hs : ∀ c, (∀ m, c ≠ .own m) → c ∈ s)
    (cn : ∀ ke, (A ke).Cn m) (wr : ∀ t ke, (ledger P S Q (2 ^ w) par A t ke).Wr (2 ^ w) n q d)
    (oc : ∀ t ω, (world Q J (ledger P S Q (2 ^ w) par A t) ω).Once U [])
    (bd : ∀ t ke o τ, let g := ideal (play P S (((A ke).fix Q o [] τ).side P t)) .init
      Bounded (2 ^ w) Q' Z g (fun _ => none) ∧ Counted (2 ^ w) Q' g fun _ => none) {δ εi εa : ℚ}
    (hδ : ∀ g c, avg (2 ^ w) (fun e => one (c = (Q.enc (Q.gen g).1 e).1)) ≤ δ)
    (h : ∀ t b x T, x :: T <:+ List.finRange G ×ˢ List.range n → let r := red' Q J b (ledger P S Q (2 ^ w) par A t)
      |Ex (2 ^ w) s (fun ω => ind' Q J (2 ^ w) b false (r ω T x)) - Ex (2 ^ w) s fun ω => ind' Q J (2 ^ w) b true (r ω T x)| ≤ εi ∧
      |Ex (2 ^ w) s (fun ω => ano' Q J (2 ^ w) b false fun k _ c => .coin (r ω T x k c)) -
        Ex (2 ^ w) s fun ω => ano' Q J (2 ^ w) b true fun k _ c => .coin (r ω T x k c)| ≤ εa) :
    let side := fun t => Ex (2 ^ w) s fun ω =>
      Ex (2 ^ w) (List.range (2 * U)) fun σ => (((world Q J (ledger P S Q (2 ^ w) par A t) ω).code Q false).many σ).pr (2 ^ w) true fun _ => none
    |side false - side true| ≤ 2 * (Q' * (Z + Z) / (2 ^ w : Nat) +
      (8 * n + 2 * U) * (q / (2 ^ w : Nat)) + n * q * δ + G * n * (εi + εa + 2 * d * δ)) := by
  have hN : 0 < 2 ^ w := by positivity
  have a := fun t => abs_le.1 (enc_memo_alone Q J _ hs (wr t) (oc t) hδ (h t))
  have c := abs_le.1 (Ex_near' hN s (c := 2 * Q' * (Z + Z) / (2 ^ w : Nat))
    (f := fun ω => ((world Q J (ledger P S Q (2 ^ w) par A false) ω).pure Q).pr (2 ^ w) true fun _ => none)
    (g := fun ω => ((world Q J (ledger P S Q (2 ^ w) par A true) ω).pure Q).pr (2 ^ w) true fun _ => none) fun ω => by
      simp only [world, ledger_eq hN A _ (cn _)]
      refine avgs_near hN _ fun τ => ?_
      obtain ⟨x, e⟩ := PrunedLedger.paired_game hP hS hN _ (bd false (kes Q ω) _ τ).1 (bd false _ _ τ).2 (bd true _ _ τ).1 (bd true _ _ τ).2
      rw [pr_real hP hS hN _ (x ++ (_ ++ _)) fun _ m => List.mem_append_right _ (List.mem_append_left _ m),
        pr_real hP hS hN _ _ fun _ m => List.mem_append_right _ (List.mem_append_right _ m)]
      exact e _ (List.subset_append_left ..))
  have a0 := a false; have a1 := a true
  rw [mul_assoc, mul_div_assoc] at c
  intro side; simp only [side]; rw [abs_le]; constructor <;> linarith
/-- Other accounts, payees, keys, values and texts. At the end the holder of the key unmasks the entry, and its note
is the pair at pl; a filler (fl) fails that test. -/
def memos (fl : Bool) (ke : Fin 2 → Nat) : AdvM 2 2 :=
  .move (.plan fun s => if s then (1, ⟨[], [(.addr 1 3, 7), (.addr 1 1, 30)], .addr 0 2, 3, 2, -40, 77, [4], 9, [9]⟩, .fresh 1)
    else (0, ⟨[], [(.addr 0 1, 30), (.addr 0 0, 5)], .addr 0 2, 5, 3, -40, 77, [4], 8, [9]⟩, .fresh 0)) fun _ =>
  .entry (fun s => if fl then none else some (if s then ⟨0, 1, 1, 6, 8, 70⟩ else ⟨0, 0, 0, 4, 8, 71⟩)) fun e =>
  .move (.release 0 [] 0 1) fun
  | .form Y _ => .field 0 (Y.eff.a 1) (fun s => (2, s.toNat)) fun _ => .dec 0 (e.headD 0 + 1) fun _ =>
    .out ((List.finRange 2).any fun i => let H := ToySizeRuns.H; let w := (e.getD · 0); let hc := M.G H 13 [w 0]
      let μ := M.G H 14 [(ToySizeRuns.kem.dec (ke i - 1) (w 0)).getD 0, M.G H 6 [ke i], hc]
      let p := Y.pairs.getD (w 2 ^^^ M.pad H 0 1 [μ]) (0, 0); let pk := w 5 ^^^ M.pad H 7 0 [μ, p.1]
      let hr := M.G H 7 [M.G H 6 [ke i], pk, 8]; let ξ := w 3 ^^^ M.pad H 6 0 [μ, p.1]
      M.cmOf H (M.noteOf H (M.fpOf H 3 (w 1 ^^^ M.pad H 0 0 [μ]) pk hr) pk ξ (w 7 ^^^ M.pad H 3 0 [ξ, hc])
        (w 10 ^^^ M.pad H 3 3 [ξ, hc]) hr p.2) = p.1)
  | _ => .out false
/-- The identity, by cases. In evK and hdK, which are evE and hd otherwise, it makes the rest of a run a nested evaluation. -/
private def keep {G} : E2 G → E2 G
  | .ret b => .ret b | .ask c k => .ask c k | .coin k => .coin k | .dec i c k => .dec i c k
  | .pay i y sa he hr fp ψ pl k => .pay i y sa he hr fp ψ pl k | .field a par A m k => .field a par A m k
private theorem keep_eq {G} (e : E2 G) : keep e = e := by cases e <;> rfl
mutual
private def evK {G} : T → Table Tag → (Nat → Table Tag → E2 G) → E2 G
  | .h t a, π, k => evKs a π fun vs π => keep (lookE (.call t vs) π k) | x, π, k => evE x π k
private def evKs {G} : List T → Table Tag → (List Nat → Table Tag → E2 G) → E2 G
  | [], π, k => k [] π | x :: a, π, k => evK x π fun v π => evKs a π fun vs π => k (v :: vs) π
end
mutual
private theorem evK_eq {G} : ∀ x π k, @evK G x π k = evE x π k
  | .w _, _, _ | .atom _, _, _ => rfl
  | .h t a, π, k => by simp only [evK, evE, keep_eq, evKs_eq a]
private theorem evKs_eq {G} : ∀ a π k, @evKs G a π k = evEs a π k
  | [], _, _ => rfl
  | x :: a, _, _ => by simp only [evKs, evEs, evK_eq x, evKs_eq a]
end
private def hdK (Q : M.Kem) (N : Nat) {G} : Play Tag → Table Tag → E2 G
  | .ret b, _ => .ret b | .ask t a k, π => lookE (.call t a) π fun v => hdK Q N (k v)
  | .dec (.w n) k, π => call Q N π (fun v => hdK Q N (k v)) (decode n)
  | .shw x k, π | .dec x k, π => evK x π fun v => hdK Q N (k v)
  | .test x y k, π => evK x π fun u π => evK y π fun v => hdK Q N (k (u = v))
private theorem hd_eq : @hd = @hdK := by
  funext Q N G p; induction p with
  | dec x k ih => funext π; cases x <;> simp only [hd, hdK, evK_eq, ih]
  | _ => funext π; simp only [hd, hdK, evK_eq, *]
set_option maxRecDepth 100000 in
theorem enc_memo_run : [(false, false), (false, true), (true, false)].map (fun x => (((world ToySizeRuns.kem ToySizeRuns.mix (ledger rows (toy .Q 2) ToySizeRuns.kem (2 ^ 89) 3
  (memos x.1) x.2) fun | .g i => 50 + 9 * i | _ => 1).code ToySizeRuns.kem false).many (· + 500)).run ToySizeRuns.H
  ((List.range 200).map (ToySizeRuns.mix 3))) = [true, true, false] := by
  unfold ledger; rw [hd_eq]; decide +kernel
end PrunedLedger.LedgerResults

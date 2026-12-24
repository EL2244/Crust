import LinkProofs.FramesHeaders
import LinkProofs.AddersShifts
import Proofs.Lists
/-! Ticks, climbs, descents. -/
set_option maxRecDepth 8000
namespace PrimeDesign.CircuitLink
attribute [local irreducible] swap Dv.val
variable {X : Ctx} {y : Tab} {E : Env} {C : Ev → Prop} {A}
theorem eps_name (w : Wd X y E C) (k : Kind) : Ok E C (name cf k []) (swap (eps X.z k)) := by
  have f := w.fix
  simp only [fixed, ok_bind, ok_mapM] at f
  obtain ⟨_, _, ns, f, _⟩ := f
  obtain ⟨n, _, hn, _⟩ := f.left k (by cases k <;> simp)
  have g := hn
  have e : name cf k [] = PrimeDesign.h .ch (.replicate 16 0) >>= fun r => PrimeDesign.h .list [k.w, num (0 : K).toNat, r] := rfl
  rw [e, ok_bind] at g
  obtain ⟨r, h1, h2⟩ := g
  have h1 := (ok_h.mp h1).2.symm.trans (w.fr _ _ (fr_words rfl))
  have h2 := (ok_h.mp h2).2.symm.trans (w.fr _ _ (fr_list ..))
  rw [List.map_replicate, swap_zero] at h1
  rw [h1, swap_swap] at h2
  exact (show n = swap (eps X.z k) from h2) ▸ hn
theorem em_ok (w : Wd X y E C) : Hs E C .em [] (swap (hx X.z .em [0])) := by
  have f := w.fix
  simp only [fixed, ok_bind, ok_h] at f
  obtain ⟨_, _, _, _, _, f, _⟩ := f
  exact ⟨f.1, w.fr _ _ fr_em⟩
theorem lec_ok (o : X.Ok y) {a c} : Sp (lec X a c) fun _ => (ev y a).toNat ≤ c.toNat := (le_ok o).mono fun _ h => by rwa [ev_k o] at h
theorem top_take {x : Dv} {l : List (Form × Dv × Dv × Dv)} {j} (h : j ≤ l.length) : (x :: outs l)[j]!.val y = topOf y (x.val y) (l.take j) := by
  induction l generalizing x j with
  | nil => cases h; rfl
  | cons p l ih =>
    cases j with
    | zero => rfl
    | succ j => exact ih (x := p.2.2.2) (Nat.le_of_succ_le_succ h)
theorem up_path (o : X.Ok y) {t x n} : Sp (up X t x n) fun r => ∃ l, l.length ≤ n ∧ ev y r.1 = .ofNat 64 l.length ∧ Path X y t (x.val y) l ∧ r.2.val y = topOf y (x.val y) l :=
  (climb_ok o).bind fun p hp => (unary_ok o).bind fun u ⟨j, hu⟩ => (pick_ok o hu (by simp [outs, hp.1])).bind fun _ h => .pure <| by
    have : j ≤ p.length := hp.1 ▸ hu.1
    exact ⟨p.take j, by rw [List.length_take]; have := hu.1; omega, by rw [List.length_take, Nat.min_eq_left this]; exact numF_ok o hu, hp.2.take j, h.trans (top_take this)⟩
theorem RI.kids (R : Raw X y A) {l r o} (h : RI A o) (c : Cl X y .rn [l, r] o) : RI A l ∧ RI A r := by
  have c := R.cl (by decide) (by simp) (by simp) c
  cases h with
  | zero => exact (R.nz c).elim
  | leaf _ _ d => cases (R.inj c d).1
  | node a b d => cases (R.inj c d).2; exact ⟨a, b⟩
theorem RI.path (R : Raw X y A) : ∀ {l x}, Path X y .rn x l → RI A (topOf y x l) → RI A x
  | [], _, _, h => h
  | _ :: _, _, ⟨h1, h2, h3⟩, h => h1.elim (fun e => e.2 ▸ ((RI.path R h3 h).kids R h2).1) fun e => e.2 ▸ ((RI.path R h3 h).kids R h2).2
end PrimeDesign.CircuitLink

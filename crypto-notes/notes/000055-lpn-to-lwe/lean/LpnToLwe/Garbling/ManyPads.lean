import LpnToLwe.Basic.Instances

/-! # Many pads from one family -/

noncomputable section
namespace LpnToLwe
open Complexity Cryptography Finset

variable {Q : ℕ} [NeZero Q] {ι N : Type} [Fintype ι] [Fintype N] {d b S : ℕ} {ε : ℝ}

/-- The pad `P(κ) + e` with a fresh key and a fresh noise. -/
def Pad.sample (pad : Pad Q ι d b) (P : Fin d → Str b → ι → ZMod Q) : Law (ι → ZMod Q) :=
  ((unif (Fin d → Str b)).prod pad.noise).map fun p => ∑ l, P l (p.1 l) + p.2

/-- Pads with independent keys and noises are jointly pseudorandom, given their common family `P`. -/
theorem Pad.Secure.many {pad : Pad Q ι d b} (h : pad.Secure S ε) (N : Type) [Fintype N] :
    (pad.family.bind fun P => ((pad.sample P).iid N).map (Prod.mk P)) ≋[S, Fintype.card N * ε]
      pad.family.prod (unif (N → ι → ZMod Q)) := by
  classical
  let mixed (s : Finset N) (P) (ν : N) := if ν ∈ s then pad.sample P else unif (ι → ZMod Q)
  suffices ∀ s : Finset N, (pad.family.bind fun P => (Law.pi (mixed s P)).map (Prod.mk P)) ≋[S, #s * ε]
      pad.family.prod (unif (N → ι → ZMod Q)) by simpa [mixed] using this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa [mixed, unif_fun N, Law.prod] using .refl _
  | insert ν s new ih =>
    rw [card_insert_of_notMem new]
    refine (AffIndist.trans (ε := ε) ?_ ih).le (by push_cast; linarith)
    -- The keys and noises of the other pads are advice.
    let advice := (((unif (Fin d → Str b)).prod pad.noise).prod (unif (ι → ZMod Q))).iid N
    let others (a : N → ((Fin d → Str b) × (ι → ZMod Q)) × (ι → ZMod Q)) (P : Fin d → Str b → ι → ZMod Q) (k : N) :=
      if k ∈ s then ∑ l, P l ((a k).1.1 l) + (a k).1.2 else (a k).2
    have draw (P) : Law.pi (mixed s P) = advice.map (others · P) := by
      refine .trans (congrArg Law.pi (funext fun k => ?_))
        (Law.pi_map _ fun k (a : ((Fin d → Str b) × _) × _) => if k ∈ s then ∑ l, P l (a.1.1 l) + a.1.2 else a.2)
      by_cases hk : k ∈ s <;> ext <;> simp [mixed, hk, Pad.sample, Law.ex_prod]
    have plant (P) (χ : Law (ι → ZMod Q)) : (Law.pi (Function.update (mixed s P) ν χ)).map (Prod.mk P) =
        χ.bind fun z => advice.map fun a => (P, fun k => if k = ν then z else others a P k) := by
      rw [Law.pi_update, draw]
      simp only [← Function.update_apply, Law.map, Law.bind_bind, Law.pure_bind]
      exact Law.bind_comm advice χ _
    refine (AffIndist.reduce h advice (fun a q => (q.1, fun k => if k = ν then q.2 else others a q.1 k))).congr
      ?_ ?_ <;> simp only [Law.prod, Law.bind_bind] <;> refine pad.family.bind_congr fun P => ?_
    · refine (plant P (pad.sample P)).symm.trans ?_
      congr 2; funext k; by_cases hk : k = ν <;> simp [mixed, hk]
    · refine (plant P (unif _)).symm.trans ?_
      congr 2; funext k; by_cases hk : k = ν <;> simp [mixed, hk, new]

end LpnToLwe

import Vrf.Lattice.Proof.Secrecy.Plan
import Vrf.Math.Fresh
/-! # The law of the key under the random oracle -/
noncomputable section
namespace Vrf.Lattice.Secrecy
open Classical Common Core Streams Math
variable (P : Params)

/-- The key from its secrets and matrices. -/
def made {P : Params} (S : Secrets P) (repeats : List Bool) (A : Shared P) (A7 : Mat 1 P.bind P.n6) : Key P :=
  (⟨.make A S, .make A7 S, repeats⟩, S)
theorem fresh_shared : FreshOn (fun _ => unif P.Stream) (fun z => kind P z = .matrix) (shared P) (sharedLaw P) := fun T e => by
  have h := FreshOn.each (ν := fun _ : Bytes => unif P.Stream) (n := 6) (C := fun i z => z = xofIn P 0 (matrixData i))
    (p := fun i => xof P 0 [Fin.ofNat 256 (i.val + 1)]) (μ := fun _ => unif P.Stream)
    (fun i T e => by
      have : T (xofIn P 0 [Fin.ofNat 256 (i.val + 1)]) = none := e _ rfl
      change lazy _ (.ask _ .ret) T = _
      simp only [lazy, this]; exact PMF.bind_pure _)
    (fun i j l => Avoids.call fun c => l (matrixData_injective (xofIn_inj.1 c).2)) T
    fun z ⟨i, c⟩ => e z (c ▸ kind_matrix i)
  rw [shared, sharedLaw, unif_pi (n := 6), ← h, lazy_eq_lawWith, lazy_eq_lawWith, PMF.map_comp]
  exact (congrArg _ (lawWith_map ..)).trans (PMF.map_comp ..)
theorem avoids_shared {C : Bytes → Prop} (h : ∀ z, kind P z = .matrix → ¬ C z) : Avoids C (shared P) :=
  Avoids.map _ (Avoids.each fun i => Avoids.call (h _ (kind_matrix i)))
theorem fresh_keyFrom (S : Secrets P) (rep : List Bool) :
    FreshOn (fun _ => unif P.Stream) (fun z => kind P z = .matrix ∨ kind P z = .bind) (keyFrom P S rep)
      ((sharedLaw P).bind fun A => (bindingLaw P).map (made S rep A)) := fun T e => by
  rw [keyFrom, lazy_after (avoids_shared P (C := fun z => kind P z = .bind) fun z a b => by simp [a] at b)
    (F := fun A => (bindingLaw P).map (made S rep A)), fresh_shared P T fun z c => e z (.inl c)]
  intro A T' e'
  have : T' (xofIn P 2 (Head.make A S).bytes) = none := (e' _ (kind_bind _)).trans (e _ (.inr (kind_bind _)))
  change lazy _ (.ask (xofIn P 2 (Head.make A S).bytes) fun v => .ret (made S rep A (.draw _ _ _ P.q v))) T' = _
  simp only [lazy, this, bindingLaw, PMF.map_comp]; rfl
theorem law_keyFrom (S : Secrets P) (rep : List Bool) :
    (rom P).law (keyFrom P S rep) = (sharedLaw P).bind fun A => (bindingLaw P).map (made S rep A) := (fresh_keyFrom P S rep).law
theorem law_idealKey : (rom P).law (idealKey P) = (idealSecrets P).bind fun S => (repeatsLaw P).bind fun rep =>
    (sharedLaw P).bind fun A => (bindingLaw P).map (made S rep A) := by
  simp only [idealKey, Env.law_sample_seq, law_keyFrom]
theorem mean_idealKey (φ : Key P → ENNReal) : mean ((rom P).law (idealKey P)) φ = mean (idealSecrets P) fun S =>
    mean (repeatsLaw P) fun rep => mean (sharedLaw P) fun A => mean (bindingLaw P) fun A7 => φ (made S rep A A7) := by
  simp only [law_idealKey, mean_bind, mean_map]
@[simp] theorem pk_length {P : Params} (k : Public P) : k.pk.length = P.offset 7 := keyBytes_length ..
end Vrf.Lattice.Secrecy

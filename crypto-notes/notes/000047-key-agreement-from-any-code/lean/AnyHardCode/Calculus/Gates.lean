import AnyHardCode.Calculus.Derivations
import AnyHardCode.Calculus.Sharings

/-! # A gate applied to lines

To write a secret behind a gate, we share it and write each share in its own line. (Since the secret may have no sharing,
we share a random pad, and give the difference between the secret and the pad in the clear.) Derivations for the inputs
can be run side by side inside the gate. -/

noncomputable section
namespace AnyHardCode
open Complexity

variable {F : Type} [Field F] [Fintype F] [Coded F] {ι : Type} [Fintype ι] [Coded ι]

/-- The line whose input `i` carries the line `A i`. -/
def gate (Ξ : Gate F ι) (A : ι → Line F) : Line F where
  Data := F × Tuple fun i => (A i).Data
  write v := Ξ.draw.bind fun p => (Law.pi fun i => (A i).write (p.2 i)).map fun d => (v - p.1, ⟨d⟩)
  rewrite a b d := Ξ.draw.bind fun p =>
    (Law.pi fun i => (A i).rewrite a (p.2 i) (d.2.get i)).map fun d' => (a * d.1 + b - p.1, ⟨d'⟩)
  rewrite_eq {v _} h a b := by
    simp only [Law.mem_support_bind, Law.mem_support_map, Law.mem_support_pi, Gate.mem_draw] at h
    obtain ⟨p, shares, d, holds, rfl⟩ := h
    refine Eq.trans (Law.bind_congr _ fun q => ?_) (Gate.draw_shift (shares.mul a) _)
    simp only [fun i => (A i).rewrite_eq (holds i)]
    exact Law.map_congr _ fun _ => Prod.ext (by dsimp only; ring) rfl

efficient gate by constructor <;> by_parts

/-- Conjunction. -/
@[efficient] abbrev Line.all (A : ι → Line F) : Line F := gate (.all F ι) fun i => A i

/-- Disjunction. -/
@[efficient] abbrev Line.any (A : ι → Line F) : Line F := gate (.any F ι) fun i => A i

open Lean TSyntax.Compat in
@[inherit_doc Line.all] scoped macro "⋀ " xs:explicitBinders ", " A:term:30 : term => expandExplicitBinders ``Line.all xs A
open Lean TSyntax.Compat in
@[inherit_doc Line.any] scoped macro "⋁ " xs:explicitBinders ", " A:term:30 : term => expandExplicitBinders ``Line.any xs A

/-! ## The parts of a writing -/

/-- A writing behind a gate, from its part in the clear and the writings of the shares. -/
def join (Ξ : Gate F ι) (A : ι → Line F) (t : F) (d : ∀ i, (A i).Data) : (gate Ξ A).Data := (t, ⟨d⟩)

variable {Ξ : Gate F ι} {A B : ι → Line F} {v t : F}

/-- The part in the clear. -/
def inClear (d : (gate Ξ A).Data) : F := d.1

/-- The writing of share `i`. -/
def part (d : (gate Ξ A).Data) (i : ι) : (A i).Data := d.2.get i

efficient join by exact ht.pair (Tuple.ptime_mk hd)
efficient inClear by exact PTree.fst hd
efficient part by exact PTime.app _ _ (Tuple.ptime_get (d := fun a => (d a).2) hι (PTree.snd hd)) hi

theorem holds_join {d : ∀ i, (A i).Data} {c : ι → F} (shares : Ξ.Shares (v - t) c) (holds : ∀ i, (A i).Holds (c i) (d i)) :
    (gate Ξ A).Holds v (join Ξ A t d) :=
  Law.mem_support_bind.2 ⟨(v - t, c), Gate.mem_draw.2 shares,
    Law.mem_support_map.2 ⟨d, Law.mem_support_pi.2 holds, Prod.ext (sub_sub_cancel ..) rfl⟩⟩

theorem holds_parts {d : (gate Ξ A).Data} (h : (gate Ξ A).Holds v d) :
    ∃ c, Ξ.Shares (v - inClear d) c ∧ ∀ i, (A i).Holds (c i) (part d i) := by
  obtain ⟨p, shares, h⟩ := Law.mem_support_bind.1 h
  obtain ⟨d, holds, rfl⟩ := Law.mem_support_map.1 h
  exact ⟨p.2, (Gate.mem_draw.1 shares).congr (sub_sub_cancel ..) fun _ => rfl, Law.mem_support_pi.1 holds⟩

theorem Line.Holds.rewrite {A : Line F} {d d' : A.Data} {a b w : F} (h : A.Holds v d) (mem : d' ∈ (A.rewrite a b d).support)
    (value : a * v + b = w := by ring) : A.Holds w d' := by
  rwa [A.rewrite_eq h, value] at mem

/-- A gate hides its secret perfectly if some sharing of 1 lies on inputs that do. -/
theorem gate_write_eq {c : ι → F} (witness : Ξ.Shares 1 c) (hidden : ∀ i, c i ≠ 0 → ∀ v, (A i).write v = (A i).write 0)
    (v : F) : (gate Ξ A).write v = (gate Ξ A).write 0 := by
  refine (Gate.draw_shift (witness.mul v) _).symm.trans (Law.bind_congr _ fun p => ?_)
  have same (i : ι) : (A i).write (v * c i + p.2 i) = (A i).write (p.2 i) := by
    by_cases h : c i = 0
    · simp [h]
    · rw [hidden i h, hidden i h (p.2 i)]
  simp only [same]
  exact Law.map_congr _ fun _ => Prod.ext (by dsimp only; ring) rfl

/-! ## Inferences inside a gate -/

/-- One round at each input. Bob shares `u` and Alice shares `ρ`, so Bob gets a uniform sharing of `ρ + s u`. -/
def Round.inGate (Ξ : Gate F ι) (R : ι → Round F) : Round F where
  premise := gate Ξ fun i => (R i).premise
  conclusion := gate Ξ fun i => (R i).conclusion
  Memo := ∀ i, (R i).Memo
  Request := F × Tuple fun i => (R i).Request
  Reply := F × Tuple fun i => (R i).Reply
  ask u := Ξ.draw.bind fun p => (Law.pi fun i => (R i).ask (p.2 i)).map fun z =>
    (fun i => (z i).1, u - p.1, ⟨fun i => (z i).2⟩)
  relay d := ((gate Ξ fun i => (R i).premise).rewrite 1 0 d).bind fun d =>
    (Law.pi fun i => (R i).relay (part d i)).map fun q => (inClear d, ⟨q⟩)
  reply s ρ q := Ξ.draw.bind fun p => (Law.pi fun i => (R i).reply s (p.2 i) (q.2.get i)).map fun r =>
    ((if s then q.1 else 0) + ρ - p.1, ⟨r⟩)
  read m r := (Law.pi fun i => (R i).read (m i) (r.2.get i)).map fun d => join Ξ (fun i => (R i).conclusion) r.1 d
  relay_eq {u _} h := by
    rw [Line.rewrite_eq _ h, one_mul, add_zero]
    refine Ξ.draw.bind_congr (f := fun p => (Law.pi fun i => (R i).premise.write (p.2 i)).bind fun d =>
      (Law.pi fun i => (R i).relay (d i)).map fun q => (u - p.1, Tuple.mk q))
      (g := fun p => (Law.pi fun i => (R i).ask (p.2 i)).map fun z => (u - p.1, ⟨fun i => (z i).2⟩)) fun p => ?_
    refine (Law.bind_congr_support _ fun d hd => ?_).trans (Law.bind_const _ _)
    simp only [fun i => (R i).relay_eq (Law.mem_support_pi.1 hd i), Law.pi_map, Law.map_map]
  hide {u _ _} h ρ := by
    simp only [Law.mem_support_bind, Law.mem_support_map, Law.mem_support_pi, Gate.mem_draw, Prod.mk.injEq] at h
    obtain ⟨p, shares, z, asked, -, rfl⟩ := h
    refine Eq.trans (Law.bind_congr _ fun q => ?_) (Gate.draw_shift shares _)
    simp only [fun i => (R i).hide (m := (z i).1) (q := (z i).2) (asked i), add_comm (q.2 _)]
    exact Law.map_congr _ fun _ => Prod.ext (by simp; ring) rfl
  hold {u _ _} h ρ _ hr _ hd := by
    simp only [Law.mem_support_bind, Law.mem_support_map, Law.mem_support_pi, Gate.mem_draw, Prod.mk.injEq] at h hr hd
    obtain ⟨p, -, z, asked, rfl, rfl⟩ := h
    obtain ⟨q, shares, r, replied, rfl⟩ := hr
    obtain ⟨d, read, rfl⟩ := hd
    exact holds_join (shares.congr (by simp) fun _ => rfl) fun i =>
      (R i).hold (m := (z i).1) (q := (z i).2) (asked i) _ _ (replied i) _ (read i)

efficient Round.inGate by constructor <;> by_parts

/-- Derivations at all the inputs of a gate, side by side. -/
def inGate (Ξ : Gate F ι) (d : ∀ i, A i ⊢ B i) : gate Ξ A ⊢ gate Ξ B where
  length := Finset.univ.sup (fun i => (d i).length) + 1
  round j := if j ≤ Finset.univ.sup fun i => (d i).length then .inGate Ξ fun i => (d i).round j else .id (gate Ξ fun i => B i)
  first := by rw [ite_eq_left (Nat.zero_le _)]; exact congrArg (gate Ξ) (funext fun i => (d i).first)
  linked j := by
    split_ifs with h h' h'
    · exact congrArg (gate Ξ) (funext fun i => (d i).linked j)
    · exact congrArg (gate Ξ) (funext fun i => (d i).conclusion_done
        ((Finset.le_sup (f := fun i => (d i).length) (Finset.mem_univ i)).trans (by omega)))
    · omega
    · rfl
  done j h := ite_eq_right (by omega)

efficient inGate by
  clear hA hB
  have := hd.target
  polytime

end AnyHardCode

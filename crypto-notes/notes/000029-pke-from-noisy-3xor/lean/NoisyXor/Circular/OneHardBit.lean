import NoisyXor.Circular.Instances
import NoisyXor.Generator.SumOfCopies

/-! # From a weak pad to one very hard bit

This file takes the place of the lemma of Three XORs that concentrates the hardness in a single hidden bit. Suppose that
the parameter and the hidden bits determine one more string, a *pad*, that looks somewhat uniform given the instance. The
sum of the pads of many independent instances then looks very uniform, by the XOR lemma. Make this sum the label of a new
hidden bit. Both strings of that bit look uniform, so they do not tell which of them is the label. -/

noncomputable section
namespace NoisyXor.Circular
open Complexity Cryptography
open LpnObfuscation (planted)

variable {G : GateSet} {R V S : Type} [Fintype S] {T s L L' ν : ℕ} {ε : ℝ}

/-- An instance, together with its pad. -/
def withPad [Finite V] (φ : R × (V → F2) → V → S → F2) (pad : R × (V → F2) → S → F2) (draw : Law (R × (V → F2))) :
    Law ((R × (V → F2 → S → F2)) × (S → F2)) :=
  draw.bind fun p => (planted p.2 (φ p)).map fun Y => ((p.1, Y), pad p)

/-- Some instances of size `T` have a pad that looks uniform and independent of the instance. -/
def HasPad (G : GateSet) (S : Type) [Fintype S] (T s : ℕ) (ε : ℝ) : Prop :=
  ∃ (R V : Type) (_ : Bits R) (_ : Fintype V) (φ : R × (V → F2) → V → S → F2) (pad : R × (V → F2) → S → F2)
    (draw : Law (R × (V → F2))) (seen : Law (R × (V → F2 → S → F2))),
    Fintype.card V ≤ T ∧ len R ≤ T ∧ HasCirc φ T ∧ HasCirc pad T ∧ withPad φ pad draw ≈[G; s, ε] seen.prod (unif _)

/-! ## Adding up pads -/

theorem joint_iid {X Y : Type} (pub : Law X) (out : X → Law Y) (J : Type) [Finite J] :
    (joint pub out).iid J = (pub.iid J).bind fun w => (Law.pi fun j => out (w j)).map fun y j => (w j, y j) :=
  (Law.pi_bind (fun _ : J => pub) fun _ x => (out x).map (Prod.mk x)).trans <|
    Law.bind_congr _ fun w => Law.pi_map (fun j => out (w j)) fun j => Prod.mk (w j)

/-- Any pair can be drawn one component after the other. -/
theorem exists_joint {X Y : Type} (μ : Law (X × Y)) : ∃ pub out, μ = joint pub out := by
  refine ⟨μ.map Prod.fst, fun x => (μ.cond (·.1 = x)).map Prod.snd, (μ.map_bind_cond Prod.fst).symm.trans ?_⟩
  refine Law.bind_congr_support _ fun x hx => ?_
  rw [Law.map_map]
  refine (Law.map_id _).symm.trans (Law.map_congr_support _ fun w hw => ?_)
  exact Prod.ext ((Law.mem_support_cond (μ := μ) (E := (·.1 = x)) (Law.mass_pos hx)).1 hw).2 rfl

theorem sum_of_pads {X : Type} [Bits X] {μ : Law (X × (S → F2))} {seen : Law X} {E N : ℕ}
    (weak : μ ≈[G; 2 ^ L', 1 / 8] seen.prod (unif _)) (few : Fintype.card S ≤ 2 ^ N) (many : E + N + 3 ≤ ν)
    (level : L + 20 * (ν + 1) ≤ L') : ∃ seen' : Law (Fin ν → X),
      ((μ.iid (Fin ν)).map fun w => (fun m => (w m).1, ∑ m, (w m).2)) ≈[G; 2 ^ L, 1 / 2 ^ E] seen'.prod (unif _) := by
  obtain ⟨pub, out, rfl⟩ := exists_joint μ
  have first : (joint pub out).map Prod.fst = pub := by simp [joint]
  have given := weak.prod_map_fst.mono le_rfl (show _ ≤ (1 / 4 : ℝ) by norm_num)
  rw [first] at given
  rw [joint_iid]
  exact ⟨_, LooksUniformGiven.sum_of_copies given few many level⟩

theorem planted_side_by_side {J P : Type} [Finite J] [Finite V] [Finite P] [Nonempty P] (c : J → V → F2) (ℓ : J → V → P) :
    planted (fun i : J × V => c i.1 i.2) (fun i => ℓ i.1 i.2) =
      (Law.pi fun j => planted (c j) (ℓ j)).map fun Y i => Y i.1 i.2 := by
  simp only [planted]
  rw [← law_pi_eq_pi fun j (other : V → P) v b => if b = c j v then ℓ j v else other v, ← law_equiv (Equiv.curry J V P).symm]
  rfl

theorem HasPad.amplify {E N : ℕ} (h : HasPad G S T (2 ^ L') (1 / 8)) (few : Fintype.card S ≤ 2 ^ N) (many : E + N + 3 ≤ ν)
    (level : L + 20 * (ν + 1) ≤ L') : HasPad G S (ν * (T + Fintype.card S)) (2 ^ L) (1 / 2 ^ E) := by
  obtain ⟨R, V, _, _, φ, pad, draw, seen, hV, hR, hφ, hpad, weak⟩ := h
  obtain ⟨seen', strong⟩ := sum_of_pads weak few many level
  let copy (m : Fin ν) (q : (Fin ν → R) × (Fin ν × V → F2)) := (q.1 m, fun v => q.2 (m, v))
  let gather {A : Type} (w : Fin ν → R × (V → A)) := (fun m => (w m).1, fun i : Fin ν × V => (w i.1).2 i.2)
  have wires (m : Fin ν) : IsProj (copy m) := by simp only [copy]; fun_prop
  have size {a : ℕ} (h : a ≤ T) : ν * a ≤ ν * (T + Fintype.card S) := Nat.mul_le_mul_left ν (by omega)
  refine ⟨Fin ν → R, Fin ν × V, inferInstance, inferInstance, fun q i => φ (copy i.1 q) i.2, fun q => ∑ m, pad (copy m q),
    (draw.iid (Fin ν)).map gather, seen'.map gather, by simpa using size hV, by simpa [len_fun] using size hR, ?_, ?_, ?_⟩
  · exact (IsProj.comp_circ (g := fun (y : Fin ν → V → S → F2) (i : Fin ν × V) => y i.1 i.2) (by fun_prop)
      (HasCirc.pi_const fun m => hφ.comp_proj (wires m))).mono (by simpa using size le_rfl)
  · exact (HasCirc.sum Finset.univ fun m _ => hpad.comp_proj (wires m)).mono (by simp [len_fun])
  · have gathered := strong.map_proj (f := fun w => (gather w.1, w.2)) (by simp only [gather]; fun_prop)
    refine ((IndistWith.of_eq ?_).trans gathered).mono le_rfl (zero_add _).le
    simp only [withPad, Law.iid]
    rw [Law.pi_bind (fun _ : Fin ν => draw) fun _ p => (planted p.2 (φ p)).map fun Y => ((p.1, Y), pad p)]
    simp only [Law.bind_map, Law.map_bind]
    refine Law.bind_congr _ fun p => ?_
    rw [Law.pi_map (fun m => planted (p m).2 (φ (p m))) fun m Y => (((p m).1, Y), pad (p m))]
    exact congrArg (Law.map · fun Y => ((fun m => (p m).1, Y), ∑ m, pad (p m)))
      (planted_side_by_side (fun m => (p m).2) fun m => φ (p m))

/-! ## The pad as a label -/

theorem HasPad.hiddenBit (h : HasPad G S T (2 ^ L) (1 / 2 ^ (L + 1))) (size : 2 * T + 1 ≤ s) : HasHiddenBit G S s L := by
  obtain ⟨R, V, _, _, φ, pad, draw, seen, hV, hR, hφ, hpad, uniform⟩ := h
  let old (q : R × (Option V → F2)) := (q.1, fun v => q.2 (some v))
  let φ' (q : R × (Option V → F2)) (o : Option V) := o.elim (pad (old q)) (φ (old q))
  let draw' (b : F2) := draw.map fun p => (p.1, fun o : Option V => o.elim b p.2)
  -- Put the pad at the value `b` of the new bit, and a uniform string at the other value.
  let attach (b : F2) (μ : Law ((R × (V → F2 → S → F2)) × (S → F2))) := (unif (S → F2)).bind fun other =>
    μ.map fun w => (w.1.1, fun o : Option V => o.elim (fun b' => if b' = b then w.2 else other) w.1.2)
  have real (b : F2) : instances φ' (draw' b) = attach b (withPad φ pad draw) := Law.ext' fun F => by
    simp only [instances, draw', attach, withPad, planted, Law.ex_bind, Law.ex_map, ex_law, ex_unif_option]
    rw [Law.ex_comm]
    refine Law.ex_congr _ fun other => Law.ex_congr _ fun p => Law.ex_congr _ fun others => ?_
    exact congrArg F (Prod.ext rfl (funext fun o => by cases o <;> rfl))
  have hidden (b : F2) : instances φ' (draw' b) ≈[G; 2 ^ L, 1 / 2 ^ (L + 1)] attach b (seen.prod (unif _)) :=
    real b ▸ IndistWith.bind _ fun other => uniform.map_proj <| IsProj.id.fst.fst.prodMk <| .pi fun o =>
      .elim o (.pi fun b' => .ite _ IsProj.id.snd (.const _)) IsProj.id.fst.snd
  have symmetric : attach 0 (seen.prod (unif _)) = attach 1 (seen.prod (unif _)) := Law.ext' fun F => by
    simp only [attach, Law.ex_bind, Law.ex_map, Law.ex_prod']
    rw [Law.ex_comm]
    refine Law.ex_congr _ fun y => Law.ex_congr _ fun y' => Law.ex_congr _ fun w => ?_
    refine congrArg (fun Y => F (w.1, fun o => o.elim Y w.2)) (funext fun b => ?_)
    rcases F2.eq_zero_or_one b with rfl | rfl <;> simp
  have wires : IsProj old := by simp only [old]; fun_prop
  refine ⟨R, Option V, inferInstance, inferInstance, φ', none, by rw [Fintype.card_option]; omega, by omega, ?_, draw',
    fun b q hq => ?_, ((symmetric ▸ hidden 0).trans (hidden 1).symm).mono le_rfl (le_of_eq (by ring))⟩
  · exact (IsProj.comp_circ (g := fun (y : (S → F2) × (V → S → F2)) (o : Option V) => o.elim y.1 y.2)
      (.pi fun o => .elim o IsProj.id.fst IsProj.id.snd) ((hpad.prodMk hφ).comp_proj wires)).mono (by omega)
  · obtain ⟨p, -, rfl⟩ := Law.mem_support_map.1 hq
    rfl

end NoisyXor.Circular

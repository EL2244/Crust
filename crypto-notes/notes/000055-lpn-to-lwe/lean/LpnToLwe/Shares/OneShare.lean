import LpnToLwe.Shares.Cost
import LpnToLwe.Shares.Joining

/-!
# One share of the joint system

A share is computed from the party's view. So we can fix the view and all copies of the generator that the party knows,
and the missing copy is still fresh. Its pads hide the columns of the input wires, and the garblings hide the others.
-/

noncomputable section
namespace LpnToLwe.Parties
open Complexity Cryptography Matrix Finset Function

variable {Q : ℕ} [NeZero Q] {ι D : Type} [Fintype ι] [Fintype D] {S d b space time : ℕ} {ε δ : ℝ}
  {sys : Parties D space} {G : Generator (sys.Wire × Fin d) b space time} {pad : Pad Q ι d b}
  (C : ∀ i, Garbling Q ι S δ (sys.publicBits G.Pub) (sys.seenWire i) (sys.removal G i))

/-! ## The reductions are affine -/

theorem collect_affine : Affine fun U : ∀ i, (sys.Wire → ι → ZMod Q) × Matrix ι (C i).Col (ZMod Q) =>
    (fun ν => ∑ i, (𝟙[sys.Sees i ν] : ZMod Q) • (U i).1 ν, fun i => (U i).2) :=
  .prodMk (.pi fun ν => .sum _ fun i => ((Affine.apply ν).comp (Affine.apply i).fst).smul _)
    (.pi fun i => (Affine.apply i).snd)

/-- The columns are affine in the family `P`. -/
theorem garbled_affine (ω pub) : Affine (garbled C ω pub) := (collect_affine C).comp <|
  .pi fun k => ((C k).affine (ω k) (sys.input k 0 pub)).comp (f := uncurry) fun _ _ _ => rfl

/-- They are also affine in the public string of any one copy of the generator. -/
theorem garbled_isPublic (a : sys.Copy) (ω P pub) : (fun fresh => garbled C ω (update pub a fresh) P) ∈
    affineIn (Set.range fun p (fresh : G.Pub → F2) => fresh p) _ := by
  refine affineIn.map (affineIn.pi fun k => affineIn.comp ((C k).isPublic (ω k) (uncurry P))
    (fun fresh => sys.input k 0 (update pub a fresh)) (Set.forall_mem_range.2 fun p h => ?_)) (collect_affine C)
  simp only [input, update_apply]
  split_ifs
  exacts [affineIn.const _, affineIn.of_bit (Set.mem_range_self p.2) h, affineIn.const _]

theorem share_affine (i view e) : Affine (share C i view e) :=
  .prodMk (fun _ _ _ => by ext (_ | _) <;> simp [Pi.single_add, Pi.single_sub]) ((Affine.const _).add Affine.id.snd)

theorem flatten_affine : Affine (flatten C) := fun _ _ _ => by ext (_ | _) <;> rfl

theorem flatten_surjective : Surjective (flatten C) := fun U =>
  ⟨(fun ν => U (.inl ν), fun k r c => U (.inr ⟨k, c⟩) r), by ext (_ | _) <;> rfl⟩

/-! ## Security -/

/-- The garblings are independent, so together they hide the parties' own columns, even given the run of party `i`. -/
theorem garbled_hides (i view pub fresh P) :
    RandomGiven S (Fintype.card sys.Party * δ) ((Law.pi fun i => (C i).coins).map fun ω =>
      (run C i (sys.input i view pub) ω, (garbled C ω (update pub (sys.missing i) fresh) P).2)) := by
  let _ := LinearOrder.lift' (Fintype.equivFin sys.Party) (Equiv.injective _)
  have all := RandomGiven.triangular
    (fun k => (C k).hides (sys.input k view (update pub (sys.missing i) fresh)) (uncurry P)) 0 fun _ _ _ _ => rfl
  convert all.map (· i) id (.apply i) .id surjective_id using 1
  · simp
  refine (Law.pi fun i => (C i).coins).map_congr fun ω =>
    Prod.ext (by simp only [run, input, update_idem]) (funext fun k => ?_)
  simpa [garbled] using (columns_eq C k (ω k) (uncurry P) view (update pub (sys.missing i) fresh)).2

/-- A share does not contain the noises of the pads that come from the missing seed. -/
theorem share_update (i view e e') : share C i view (update e (sys.missing i) e') = share C i view e := by
  refine funext fun own => congrArg (Prod.mk _ <| · + own.2) (sum_congr rfl fun a _ => sum_congr rfl fun ν _ => ?_)
  by_cases mine : sys.assigned ν a = i
  · rw [update_of_ne (mine ▸ sys.missing_assigned ν a).symm]
  · simp [mine]

/-- The matrix is pseudorandom given any one share. -/
theorem joint_hides (hG : G.Secure S ε) (hpad : pad.Secure S ε) (i : sys.Party) :
    RandomGiven S (ε + Fintype.card sys.Wire * ε + Fintype.card sys.Party * δ)
      ((joint pad C).map fun p => (p.1 i, p.2)) := by
  let coins := Law.pi fun i => (C i).coins
  -- Fix the view, the other copies and their noises. A fresh copy hides the matrix.
  have fixed (z : sys.Copy → (G.Pub → F2) × Str space) (view) (e : sys.Copy → sys.Wire → ι → ZMod Q) :=
    (hG.hides hpad coins (run C i (sys.input i view (Prod.fst ∘ z)))
      (fun ω fresh P => garbled C ω (update (Prod.fst ∘ z) (sys.missing i) fresh) P -
        (∑ a ∈ univ.erase (sys.missing i), G.pads (z a) P (e a), 0))
      (fun ω P => sub_mem (garbled_isPublic C _ ω P _) (affineIn.const _))
      (fun ω _ => (garbled_affine C ω _).sub (by unfold Generator.pads; fun_prop)) (δ := Fintype.card sys.Party * δ)
      fun fresh P => by simpa only [Prod.snd_sub, sub_zero] using garbled_hides C i view _ fresh P).map
    _ _ (share_affine C i view e) (flatten_affine C) (flatten_surjective C)
  convert RandomGiven.mixture (G.law.iid sys.Copy) fun z => RandomGiven.mixture (sys.encode fun a => (z a).2)
    fun y => RandomGiven.mixture ((pad.noise.iid sys.Wire).iid sys.Copy) (fixed z (sys.view i y)) using 1
  -- By (Independence), drawing the missing copy and its noises afresh does not change the distribution.
  ext φ
  refine (sys.ex_resample i G.law fun z view => ((pad.noise.iid sys.Wire).iid sys.Copy).ex fun e => coins.ex fun ω =>
    pad.family.ex fun P => φ (share C i view e (run C i (sys.input i view (Prod.fst ∘ z)) ω),
      flatten C (garbled C ω (Prod.fst ∘ z) P - (∑ a, G.pads (z a) P (e a), 0)))).trans ?_
  simp only [Law.ex_bind, Law.ex_map]
  refine Law.ex_congr _ fun z => Law.ex_congr _ fun y => ?_
  refine (Law.ex_comm _ _ _).trans <| (Law.ex_pi_update _ (sys.missing i) _).trans (Law.ex_congr _ fun e => ?_)
  simp only [Law.ex_comm (pad.noise.iid sys.Wire), Law.ex_comm G.law coins]
  refine Law.ex_congr _ fun ω => Law.ex_congr _ fun fresh => Law.ex_congr _ fun P => Law.ex_congr _ fun e' =>
    congrArg φ (Prod.ext ?_ (congrArg (flatten C) ?_))
  · simp only [input, comp_update, update_idem, share_update]
  · rw [comp_update, sub_sub, Prod.mk_add_mk, add_zero, ← sum_erase_add _ _ (mem_univ (sys.missing i)), update_self,
      update_self, sum_congr rfl fun a ha => by
        rw [update_of_ne (ne_of_mem_erase ha), update_of_ne (ne_of_mem_erase ha)]]

/-! ## Noise level and weight -/

variable {C} {c : Cost} {η : ℝ} {i : sys.Party}

theorem joint_noise (within : (C i).Within c) (noise : NoiseLevel η pad.noise) (hη : 0 ≤ η) :
    NoiseLevel (Fintype.card sys.Copy * (Fintype.card sys.Wire * η) + c.2.1)
      ((joint pad C).map fun p => (p.1 i).2) := by
  simp only [joint, Law.bind_map]
  refine .bind _ fun z => .bind _ fun y => ?_
  have each (p : Prop) : NoiseLevel η (pad.noise.map ((𝟙[p] : ZMod Q) • ·)) := by
    by_cases h : p
    · simpa [h] using noise
    · simpa [h, zero_law] using NoiseLevel.zero.mono hη
  have pads := NoiseLevel.sum univ fun a _ => .sum univ fun ν _ =>
    each (sys.assigned ν a = i ∧ sys.wire ν (sys.view i y))
  have total := pads.add (within.noise (sys.input i (sys.view i y) (Prod.fst ∘ z)))
  simp only [← pi_map_sum, sum_const, card_univ, nsmul_eq_mul] at total
  rw [← Law.pi_map_apply (fun i => (C i).coins) i] at total
  simp only [Law.map_map, Law.map_const]
  exact total

theorem joint_weight (within : (C i).Within c) (p) (hp : p ∈ (joint pad C).support) :
    weight (p.1 i).1 ≤ Fintype.card sys.Wire + c.2.2 := by
  simp only [joint, Law.mem_support_bind, Law.mem_support_map] at hp
  obtain ⟨z, -, y, -, e, -, ω, hω, P, -, rfl⟩ := hp
  refine (weight_sumElim _ _).trans_le (add_le_add (weight_le_card fun ν => by unfold ind; split_ifs <;> simp) ?_)
  rw [weight_sigma, sum_eq_single i (fun k _ ne => by simp [Pi.single_eq_of_ne ne, weight]) (by simp)]
  simpa [run] using within.weight _ _ (Law.mem_support_pi.1 hω i)

end LpnToLwe.Parties

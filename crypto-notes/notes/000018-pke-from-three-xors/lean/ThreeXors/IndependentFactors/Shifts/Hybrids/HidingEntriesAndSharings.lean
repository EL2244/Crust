import ThreeXors.IndependentFactors.Shifts.Hybrids.MessagesOfEntries
import ThreeXors.IndependentFactors.Shifts.Hybrids.OwnersOfKeys
import ThreeXors.IndependentFactors.Shifts.Hybrids.RedrawnKeysAreUniform
import ThreeXors.IndependentFactors.Shifts.SharingPolynomials.HidingWithPseudorandomSymbols

/-! # The hybrids for root bundles and sharing bundles

These are two of the three cases of Lemma 27.13. Let the keys of one bundle be fresh and all others fixed. The output of
a root bundle then looks uniform in its space (`entry_hide`). The output of a sharing bundle looks like four uniform
aggregates and, independently, shares whose distribution does not depend on the keys (`share_hide`). -/

noncomputable section

namespace Pke.IndependentFactors.Shift

open Pke.Keys Noise Finset Classical MvPolynomial Whole

variable {S : Whole} {s : ℕ} {ε : ℝ} {μ : Maps S s ε}

namespace Whole

/-- The value of the root `r` as a function of its own key. -/
private noncomputable def rootValue (r : S.Rt) (a : S.F.Key S.depth r) : S.Tb :=
  S.F.value (Function.update (fun _ _ => 0) r a) (r, [])

/-- The value of a root depends on no other key. -/
private theorem value_root (k : S.FKey) (r : S.Rt) : S.F.value k (r, []) = rootValue r (k r) :=
  S.F.value_congr (Function.update_self ..).symm

/-- The roots that stand for the symbols of a sharing. -/
private def shr (x : S.In × S.Ty)
    (i : S.Tgs x.1.1 × (S.stair x.1.1.1.pass).OriginSymbol S.ht S.Short S.NodeSets) : S.Rt :=
  ⟨_, S.isRoot_shr x.1 x.2 i.1 i.2⟩

private theorem shr_injective (x : S.In × S.Ty) : (shr x).Injective := fun i i' e => by
  simpa [shr, Prod.ext_iff, Subtype.ext_iff] using e

private theorem shr_mem (x : S.In × S.Ty) (i) : .inl (shr x i) ∈ S.ownShare x := .inr ⟨_, _, _, rfl, rfl⟩

/-- A loss of `ε` for each of some distinct roots is at most that for all roots. -/
private theorem card_mul_le_of_injective {I : Type} [Fintype I] {ρ : I → S.Rt} (inj : ρ.Injective) (hε : 0 ≤ ε) :
    Fintype.card I * ε ≤ Fintype.card S.Rt * ε :=
  mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Fintype.card_le_of_injective ρ inj)) hε

end Whole

namespace Maps.Keys

variable {f : S.Fixed}

/-- If all replaced keys have rank `n`, the keys of higher rank are unchanged. -/
private theorem agree_replace (k : μ.Keys) {A : Set S.Holder} {n : ℕ} (rank : ∀ h ∈ A, S.rank f.c h = n) (a) :
    Agree f.c (n + 1) (replace k A a) k :=
  fun h le => replace_of_notMem k a fun m => by have := rank h m; omega

/-- The output of a root bundle depends only on its own keys and on keys of larger rank. -/
theorem entry_dep (x : S.Shares) (e : S.Entry) {k k' : μ.Keys}
    (h : ∀ o, o ∈ S.ownEntry e ∨ e.rank f.c < S.rank f.c o → k o = k' o) : k.entry f x e = k'.entry f x e :=
  congrArg₂ (· + ·) (sum_congr rfl fun i _ => S.F.value_congr (h (.inl _) (.inl ⟨i, rfl⟩)))
    (msg_congr x e fun o le => h o (.inr le))

/-- Lemma 27.13 for a root bundle. Each root looks uniform among the tables blind to its window, so their sum looks
uniform in the space of the bundle. The message is a fixed member of that space. -/
theorem entry_hide (hε : 0 ≤ ε) {x : S.Shares} (hx : S.Fit x) (e : S.Entry) (k : μ.Keys) :
    (law fun a => Keys.entry (replace k (S.ownEntry e) a) f x e) ≈[s, Fintype.card S.Rt * ε]
      law fun t : e.space => (t : S.Tb) := by
  have inj : e.root.Injective := Entry.root_injective.comp (sigma_mk_injective (i := e))
  -- Replace the values of the roots by uniform tables, one at a time.
  have fold := Indist.pi_shift (fun i => μ.fold (fun _ _ => 0) (e.root i)) (Φ := fun w => ∑ i, w i + k.msg f x e)
    fun w i => .add_const (by simpa using isShift_eval_update w i (∑ j, X j)) _
  -- The fresh keys of the roots are independent and uniform.
  have keys := law_comp
    (law_replace k (A := S.ownEntry e) (ι := fun i => .inl (e.root i)) (Sum.inl_injective.comp inj) fun i => ⟨i, rfl⟩)
    fun b => ∑ i, rootValue (e.root i) (b i) + k.msg f x e
  -- The sum of the uniform tables is uniform in the space, and adding the message keeps it so.
  have sums := (law_comp_congr (law_sum_iSup fun i => Bl (S.rootWin (e.raw i))) (· + k.msg f x e)).trans
    (law_comp (law_add_right (⟨_, msg_mem hx e⟩ : e.space)) Subtype.val)
  -- The message does not read the fresh keys.
  simp only [entry, value_root, msg_congr x e (agree_replace k (rank_ownEntry f.c e) _)]
  exact (keys ▸ sums ▸ fold).mono le_rfl (by simpa using card_mul_le_of_injective inj hε)

/-- The left factors of the products that a sharing splits, one for each bin. -/
private noncomputable def left (k : μ.Keys) (x : S.In × S.Ty) (y : S.Tgs x.1.1) : S.Tb :=
  S.ev k.roots ((S.norm x.1.1).left y x.2)

/-- The right factors of those products. -/
private noncomputable def right (k : μ.Keys) (x : S.In × S.Ty) (y : S.Tgs x.1.1) : S.Tb :=
  S.ev k.roots ((S.norm x.1.1).right y x.2)

/-- The products that a sharing splits depend only on keys of larger rank than the sharing. -/
private theorem factors_congr (x : S.In × S.Ty) {k k' : μ.Keys} (h : Agree f.c (S.start 0 x.1.1.1.pass + 2 + 1) k k') :
    k.left x = k'.left x ∧ k.right x = k'.right x := by
  rw [← Engine.level_eq_zero x.1] at h
  exact ⟨_root_.funext fun y => ev_congr h (left_mem_rank f.c _ y _),
    _root_.funext fun y => ev_congr h (right_mem_rank f.c _ y _)⟩

/-- The output of a sharing bundle is the real view in the hiding property of its sharing, with the values of roots for
the symbols. -/
private theorem block_eq (k : μ.Keys) (x : S.In × S.Ty) : (k.shared x, k.products f x) =
    (μ.maps x.1 x.2).view (fun y => S.side f.c y.1.2) (k.left x) (k.right x) (k (.inr (.inl x)))
      fun i => rootValue (shr x i) (k (.inl (shr x i))) := by
  have put (y p) : S.ev k.roots (Print.put x.1 x.2 y p) =
      eval (fun ν => rootValue (shr x (y, ν)) (k (.inl (shr x (y, ν))))) p := by
    refine (eval₂Hom_bind₁ ..).trans (congrArg (eval · p) (funext fun ν => ?_))
    rw [Ledger.sym, dite_eq_left (S.isRoot_shr x.1 x.2 y ν)]
    exact (eval_X _).trans (value_root ..)
  refine Prod.ext (funext fun l => ?_) (funext fun y => ?_)
  · simp only [shared, Print.shLetter, Sharing.map_post, Function.comp_def, put]
    rfl
  · simp only [products, Print.fst, put, Sharing.Maps.view, Engine.share, Ledger.sharing, Stair.share_side]
    rfl

/-- The output of a sharing bundle depends only on its own keys and on keys of larger rank. -/
theorem share_dep (x : S.In × S.Ty) {k k' : μ.Keys}
    (h : ∀ o, o ∈ S.ownShare x ∨ S.start 0 x.1.1.1.pass + 2 < S.rank f.c o → k o = k' o) :
    (k.shared x, k.products f x) = (k'.shared x, k'.products f x) := by
  obtain ⟨left, right⟩ := factors_congr x fun o le => h o (.inr le)
  rw [block_eq, block_eq, left, right, h _ (.inl (.inl rfl))]
  simp only [fun i => h _ (.inl (shr_mem x i))]

/-- Lemma 27.13 for a sharing bundle. The ideal shares `U` are valid, and are chosen before the keys `k`. So the
selected shares say nothing about the shared products, even together with the aggregates. -/
theorem share_hide (hε : 0 ≤ ε) (x : S.In × S.Ty) :
    ∃ (Ξ : Type) (_ : Finite Ξ) (_ : Nonempty Ξ) (U : Ξ → S.Tgs x.1.1 → S.Out x.1.1 → Fin 2 → S.Tb),
      (∀ ξ, (S.share x.1.1 x.2).Fits (U ξ)) ∧ ∀ k : μ.Keys,
        (law fun a => (Keys.shared (replace k (S.ownShare x) a) x, Keys.products (replace k (S.ownShare x) a) f x))
          ≈[s, (Fintype.card S.Rt + 1) * ε]
          law fun q : (∀ l, (S.share x.1.1 x.2).space l) × Ξ => (fun l => (q.1 l : S.Tb), U q.2) := by
  -- The ideal shares are those in the hiding property of the sharing, for the sides that the hidden bits select.
  obtain ⟨Ξ, _, _, U, fits, hides⟩ := (μ.maps x.1 x.2).hides_values fun y => S.side f.c y.1.2
  refine ⟨Ξ, ‹_›, ‹_›, U, fits, fun k => ?_⟩
  -- That property applies because the factors lie in their spaces and the roots of the symbols look uniform.
  have main := hides (k.left x) (k.right x)
    (fun y => Symbols.eval_mem_iSup (S.F.valid_value _) (Engine.left_mem_shLeft x.1 x.2 y))
    (fun y => Symbols.eval_mem_iSup (S.F.valid_value _) (Engine.right_mem_shRight x.1 x.2 y))
    (v := fun i => rootValue (shr x i)) fun i => μ.fold (fun _ _ => 0) (shr x i)
  -- The fresh keys of the origins and of those roots are independent and uniform.
  let ι : Option _ → S.Holder := fun o => o.elim (.inr (.inl x)) fun i => .inl (shr x i)
  have inj : ι.Injective := by
    rintro (_ | i) (_ | i') e
    exacts [rfl, (nomatch e), (nomatch e), congrArg some (shr_injective x (Sum.inl.inj e))]
  have own : ∀ o, ι o ∈ S.ownShare x := fun | none => .inl rfl | some i => shr_mem x i
  have keys := law_comp ((law_comp (law_replace k inj own) Equiv.piOptionEquivProd).trans
    (law_bijective Equiv.piOptionEquivProd.bijective))
    fun ω => (μ.maps x.1 x.2).view (fun y => S.side f.c y.1.2) (k.left x) (k.right x) ω.1
      fun i => rootValue (shr x i) (ω.2 i)
  -- The factors do not read the fresh keys.
  have data (a) := factors_congr x (agree_replace k (rank_ownShare f.c x) a)
  simp only [block_eq, data]
  exact (keys ▸ main).mono le_rfl
    ((add_le_add_left (card_mul_le_of_injective (shr_injective x) hε) ε).trans_eq (add_one_mul ..).symm)

end Maps.Keys

end Pke.IndependentFactors.Shift

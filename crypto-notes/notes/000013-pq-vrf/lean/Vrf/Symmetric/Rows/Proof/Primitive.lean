import Vrf.Symmetric.Rows.Statement.Primitive
import Vrf.Symmetric.Rows.Proof.Short
import Vrf.Symmetric.Keys.Main
import Vrf.Symmetric.AnyKey.Proof.Effort
/-! # From the binding of keys to the rows -/
noncomputable section
namespace Vrf.Symmetric.Rows
open Classical Vrf.Core Vrf.Core.Proof Vole Qrom Aes
open Common hiding beside right
open Quantum (Tabled)
variable {G Z Y U P D K S X A : Type} {RG : G → Type} {V : Z → Type} {T : Y → Type} {RX : X → Type} {RS : S ⊕ X → Type}

theorem twoKeys_eq (μ : PMF U) (t : U → (y : Y) → T y) (read : P → Prog G RG D) (opens : U → P → D → K → Prop) (E : Env _ (Two RG V)) (p) :
    twoKeys μ t read opens E p = E.Pr (sample μ >>= fun u => p.via (filled (t u)) >>= fun l =>
      anyOf l fun pk => (fun d => Keys.Twice (opens u pk d)) <$> left (read pk)) := by
  unfold twoKeys; congr; funext u; congr; funext c; cases c <;> rfl
theorem atPrimitive : AtPrimitive := fun G Z Y W O P RG V T ℓ R offset wit rel Γ E A t hE => by
  rw [twoKeys_eq, show (fun c => _) = filled t from funext fun | .inl _ | .inr _ => rfl]
  refine hE.pr_le fun g => ?_
  simp only [Math.fixed_seq, Math.fixed_sample, PMF.pure_bind, via_map, Math.fixed_map, ← mean_ind_true, mean_bind, mean_map]
  refine mean_mono _ fun l _ => ?_
  rw [mean_ind_true, mean_ind_true, fixed_true _ (noDraw_anyOf (fun _ => noDraw_map _ (noDraw_left (R.plain.1 _))) _),
    fixed_true _ (noDraw_anyOf (f := fun c : ((R.frame V offset wit).core Γ).Claim => (R.frame V offset wit).twice c.1) (fun _ => noDraw_map _ (noDraw_left (R.plain.1 _))) _),
    val_anyOf, val_anyOf]
  refine ind_mono fun ⟨c, m, h⟩ => ⟨c.1, List.mem_map_of_mem m, ?_⟩
  rw [Frame.twice, val_map] at h; rw [val_map]
  obtain ⟨k, k', ne, o⟩ := h
  exact ⟨k, k', fun e => ne (e ▸ rfl), o⟩
/-- The primitive, the hash of seeds, and tables for the rest. -/
def spread (m : ∀ z, Two (fun _ => A) RX z → RS z) (x : (z : X) → RX z) (g : (z : Z) → V z) : (c : ((S ⊕ X) ⊕ Z) ⊕ Y) →
    Prog (Y ⊕ S ⊕ Empty) (Two T (Two (fun _ => A) fun _ => Unit)) (Two (Two RS V) T c)
  | .inl (.inl (.inl s)) => m (.inl s) <$> call (R := Two T (Two (fun _ => A) fun _ => Unit)) (.inr (.inl s))
  | .inl (.inl (.inr z)) => pure (m (.inr z) (x z))
  | .inl (.inr z) => pure (g z)
  | .inr y => call (R := Two T (Two (fun _ => A) fun _ => Unit)) (.inl y)
theorem counted_spread {α} {p : Prog _ (Two (Two RS V) T) α} {o o' j q d h} (c : Counted all o j q d h p) (m : ∀ z, Two (fun _ => A) RX z → RS z) (x g)
    (a : ∀ s, (o' (.inr (.inl s))).toNat ≤ (o (.inl (.inl (.inl s)))).toNat) (b : ∀ y, (o' (.inl y)).toNat ≤ (o (.inr y)).toNat) :
    Counted all o' j q d h (p.via (spread m x g)) := by
  simpa using c.via (f := spread m x g) (a' := all) (o' := o') (k := 1) fun
    | .inl (.inl (.inl s)) => (reads_call rfl ((a s).trans (by cases o _ <;> simp))).map _
    | .inr y => reads_call rfl ((b y).trans (by cases o _ <;> simp))
    | .inl (.inl (.inr _)) | .inl (.inr _) => trivial
theorem twoKeys_le [Fintype S] [Fintype A] [Nonempty A] (i : Fintype (S → A)) {μ : PMF U} {t : U → (y : Y) → T y}
    {read : P → Prog (S ⊕ X) RS D} (nr : ∀ pk, NoDraw (read pk)) {opens : U → P → D → K → Prop}
    {ν : (z : S ⊕ X) → PMF (RS z)} (m : ∀ z, Two (fun _ => A) RX z → RS z) (ν' : (z : X) → PMF (RX z))
    (hν : ∀ z, (twoLaws (fun _ => unif A) ν' z).map (m z) = ν z) {E : Env Z V} (hE : Tabled E all) {p} {c : ℝ}
    (h : ∀ x g, wins (Keys.pair μ (Keys.pair (unif (S → A)) (.pure ()))) (Keys.tabs t (Keys.tabs (V := fun _ => A) id fun _ _ => ()))
      (p.via (spread m x g)) (fun u l => ∃ pk ∈ l, Keys.Twice (opens u.1 pk (val (fun z => m z (Math.join u.2.1 x z)) (read pk)))) ≤ c) :
    twoKeys μ t read opens (beside (.random ν) E) p ≤ c := by
  rw [twoKeys_eq]
  refine pr_le_of_fill hE fun g => ?_
  rw [(Via.rename (e := id) m Function.injective_id hν).pr, Env.Pr, ← law_random_two, ← Env.Pr]
  refine pr_le_of_fill (Quantum.Lifting.tabled_random ..) fun x => le_of_eq_of_le ?_ (h x g)
  rw [(via_table i).pr, via_self, Env.Pr, Proof.law_table, wins, ← mean_ind_true]
  simp only [Keys.pair, mean_bind, mean_map, PMF.pure_map, mean_pure, via_bind, via_sample, Math.fixed_seq, Math.fixed_sample]
  rw [mean_comm]
  congr 2; funext u; congr 1; funext w
  let f : (c : (S ⊕ X) ⊕ Z) → Two RS V c := Math.join (fun z => m z (Math.join w x z)) g
  have e {α} (r : Prog _ (Two RS V) α) :
      fixed (id w) (((((r.via Proof.swap).via (Math.fill g)).via fun z => m z <$> call (id z)).via Proof.swap).via (Math.fill x)) = fixed f r := by
    simp only [via_via]
    exact Math.fixed_via _ _ _ (fun | .inl (.inl _) | .inl (.inr _) | .inr _ => rfl) r
  simp only [e]
  rw [Math.fixed_via f _ (Math.join f (t u)) (fun | .inl _ | .inr _ => rfl),
    Math.fixed_via _ (spread m x g) (Math.join f (t u)) (fun | .inl (.inl (.inl _)) | .inl (.inl (.inr _)) | .inl (.inr _) | .inr _ => rfl)]
  congr 1; funext l
  rw [mean_ind_true, fixed_true _ (noDraw_anyOf (fun _ => noDraw_map _ (noDraw_left (nr _))) _), val_anyOf]
  simp only [val_map, left, val_via]; rfl
theorem wins_le {Ω α : Type} {τ : PMF Ω} {tab : Ω → (z : Z) → V z} {p : Prog Z V α} {L : α → Prop} (hl : Leaves L p) {w w' : Ω → α → Prop}
    (h : ∀ u y, L y → w u y → w' u y) : wins τ tab p w ≤ wins τ tab p w' :=
  ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le _ fun _ _ => mean_le _ fun _ _ => ind_le_one _))
    (mean_mono _ fun u _ => mean_mono _ fun y hy => ind_mono (h u y (Math.fixed_leaves _ hl y hy)))
theorem card_take [DecidableEq P] (m : ℕ) (l : List P) : (l.take m).toFinset.card ≤ m := (List.toFinset_card_le _).trans (List.length_take_le ..)
theorem sum_law (In : Type) : ∀ z, (twoLaws (V := fun _ => Blk) (V' := fun _ => Blk × Blk) (fun _ => unif _) (fun _ => unif _) z).map id = sumLaw In z :=
  fun | .inl _ | .inr _ => PMF.map_id _
theorem mode_law (In : Type) : ∀ z, (twoLaws (V := fun _ => Blk × Blk) (V' := fun _ => Bits (Fin 192) × Blk) (fun _ => unif _) (fun _ => unif _) z).map id =
    modeLaw In z := fun | .inl _ | .inr _ => PMF.map_id _
theorem idealBinds : IdealBinds := fun In => by
  refine ⟨⟨rfl, rfl, rfl⟩, fun Z V E j q d h m hE => ⟨fun p c l => ?_, fun p c => ?_, fun p c l => ?_⟩⟩
  · refine twoKeys_le (S := Blk) (RS := SumHash In) inferInstance (aesSum In).plain.1
      (A := Blk) (RX := fun _ => Blk × Blk) (fun _ => id) _ (sum_law In) hE fun x g => ?_
    refine (wins_le (Nizk.leaves_via l _) fun u y hy ⟨pk, a, b⟩ => ?_).trans
      ((((Keys.Top.sumKey _ Blk _ fun w s => w.1 s).1 _ _ _ _ (fun _ y => (y.take m).toFinset) m fun _ _ => card_take m _).1 _ j q d h
        (counted_spread c _ x g (fun _ => le_rfl) fun _ => le_rfl)).trans_eq (mul_one_div ..))
    exact ⟨pk, by simpa [List.take_of_length_le hy] using a, b⟩
  · refine twoKeys_le (S := Blk × Fin 2) (RS := ModeHash In) inferInstance (aesMode In).plain.1
      (A := Blk × Blk) (RX := fun _ => Bits (Fin 192) × Blk) (fun _ => id) _ (mode_law In) hE fun x g => le_trans ?_
      (Keys.Top.modeHashed.1 _ _ _ (.pure ()) (fun _ _ => ()) ((fun pk => (pk.1, ![pk.2.1, pk.2.2])) <$> p.via (spread (fun _ => id) x g)) j q d h
        ((counted_spread c _ x g (fun _ => le_rfl) fun _ => le_rfl).map _))
    simp only [Keys.hashedWins, wins, via_map, Math.fixed_map, mean_map, List.mem_singleton, exists_eq_left]
    refine le_of_eq (congrArg _ (congrArg _ (funext fun u => congrArg _ (funext fun y => congrArg ind ?_))))
    simp only [Function.comp, Keys.modeKey, Fin.forall_fin_two]; rfl
  · obtain ⟨s, H⟩ := (Keys.Top.rowD Unit (.pure ())).1
    refine twoKeys_le inferInstance (Ascon128.short In).plain.1
      (A := Ascon128.Block) (RX := fun _ => Ascon128.Block) (fun | .inl _ | .inr _ => id) (fun _ => unif _)
      (fun | .inl _ | .inr _ => PMF.map_id _) hE fun x g => ?_
    refine (wins_le (Nizk.leaves_via l _) fun u y hy ⟨pk, a, k, k', ne, b⟩ => ?_).trans
      (((H _ _ _ _ (fun _ y => (y.take m).toFinset) m fun _ _ => card_take m _).1 _ j q d h
        (counted_spread c _ x g (fun _ => le_rfl) fun _ => le_rfl)).trans_eq (mul_one_div ..))
    exact ⟨pk, by simpa [List.take_of_length_le hy] using a, _, _, fun e => ne (key_inj e), b⟩
theorem calls_spread {α} {p : Prog _ (Two (Two RS V) T) α} {o o' h} (c : Law.Calls o p h) (m : ∀ z, Two (fun _ => A) RX z → RS z) (x g)
    (a : ∀ s, (o' (.inr (.inl s))).toNat ≤ (o (.inl (.inl (.inl s)))).toNat) (b : ∀ y, (o' (.inl y)).toNat ≤ (o (.inr y)).toNat) :
    Law.Calls o' (p.via (spread m x g)) h := Nizk.calls_via_one (fun
  | .inl (.inl (.inl s)) => Law.calls_map.2 (Hop.calls_call _ (a s)) | .inr y => Hop.calls_call _ (b y)
  | .inl (.inl (.inr _)) | .inl (.inr _) => trivial) c
theorem wins_one {Ω α : Type} {τ : PMF Ω} {tab : Ω → (z : Z) → V z} {Q : Type} {B : Q → Type} (p : Prog Q B α) (k : (c : Q) → Prog Z V (B c))
    (w : Ω → α → Prop) : wins τ tab ((([·]) <$> p).via k) (fun u l => ∃ a ∈ l, w u a) = wins τ tab (p.via k) w := by
  simp only [wins, via_map, Math.fixed_map, mean_map, List.mem_singleton, exists_eq_left]
theorem classicalBinds : ClassicalBinds := fun In Z V E h hE hh => by
  refine ⟨fun p c => ?_, fun p c => ?_, fun p c => ?_⟩
  · refine twoKeys_le (S := Blk) (RS := SumHash In) inferInstance (aesSum In).plain.1
      (A := Blk) (RX := fun _ => Blk × Blk) (fun _ => id) _ (sum_law In) hE fun x g => (wins_one ..).trans_le ?_
    refine (wins_le (L := fun _ => True) (Hop.leaves_true _) fun u y _ b => ?_).trans
      ((Keys.Top.sumKey _ Blk _ fun w s => w.1 s).2 _ _ _ _ (fun _ y => y) _ h hh (calls_spread c _ x g (fun _ => le_rfl) fun _ => le_rfl))
    exact b
  · refine twoKeys_le (S := Blk × Fin 2) (RS := ModeHash In) inferInstance (aesMode In).plain.1
      (A := Blk × Blk) (RX := fun _ => Bits (Fin 192) × Blk) (fun _ => id) _ (mode_law In) hE fun x g => le_trans ?_
      (Keys.Top.modeHashed.2 _ _ _ (.pure ()) (fun _ _ => ()) ((fun pk => (pk.1, ![pk.2.1, pk.2.2])) <$> p.via (spread (fun _ => id) x g)) h hh
        (Law.calls_map.2 (calls_spread c _ x g (fun _ => le_rfl) fun _ => le_rfl)))
    simp only [Keys.hashedWins, wins, via_map, Math.fixed_map, mean_map, List.mem_singleton, exists_eq_left]
    refine le_of_eq (congrArg _ (congrArg _ (funext fun u => congrArg _ (funext fun y => congrArg ind ?_))))
    simp only [Function.comp, Keys.modeKey, Fin.forall_fin_two]; rfl
  · refine twoKeys_le inferInstance (Ascon128.short In).plain.1
      (A := Ascon128.Block) (RX := fun _ => Ascon128.Block) (fun | .inl _ | .inr _ => id) (fun _ => unif _)
      (fun | .inl _ | .inr _ => PMF.map_id _) hE fun x g => (wins_one ..).trans_le ?_
    refine (wins_le (L := fun _ => True) (Hop.leaves_true _) fun u y _ ⟨k, k', ne, b⟩ => ?_).trans
      ((Keys.Top.rowD _ _).2 _ _ _ _ (fun w (y : Blk × Ascon128.Block) => (w.1 y.1, y.2)) _ h (hh.trans_le (by
        exact (Nat.sub_le ..).trans (Nat.pow_le_pow_right two_pos (by omega)))) (calls_spread c _ x g (fun _ => le_rfl) fun _ => le_rfl))
    exact ⟨_, _, fun e => ne (key_inj e), b⟩
end Vrf.Symmetric.Rows

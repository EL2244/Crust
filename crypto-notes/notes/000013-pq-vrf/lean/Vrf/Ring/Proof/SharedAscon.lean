import Vrf.Ring.Proof.SharedFits
import Vrf.Ring.Proof.SharedTwins
import Vrf.Ring.Proof.SharedComplete
import Vrf.Ring.Proof.Final
/-! # The Ascon ring VRF with the code's hashes in the shared games -/
noncomputable section
namespace Vrf.Ring
open Common Classical Vrf.Ideal Vrf.Vole Vrf.Nizk Scheme
set_option exponentiation.threshold 600
theorem spelled_some {W : Ideal.World} {V : Type} {N : ℕ} {l : List V} (h : l.length = N) : ((table W V N).spelled l).isSome := by
  subst h; rw [Members.spelled, dif_pos ⟨_, List.ofFn_getElem⟩]; rfl
theorem cards : (Fintype.card KeyBits : ℝ) = 2 ^ 160 ∧ (Fintype.card Block : ℝ) = 2 ^ 320 := by
  rw [mapsFit.1, mapsFit.2.1, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]; exact ⟨rfl, rfl⟩
namespace Setup
variable (S : Setup) (ℓ : S.Lanes) (X M : Type) [Fintype X] (W₀ : Ideal.World)
theorem coded_lawful : (S.coded ℓ X M W₀).Γ.Lawful 4 (S.np X M + 16) (S.nv X M + 16) (S.nv X M + 16) :=
  Digests.lawful (S.isLocal ℓ X M (fun _ => default) fun _ _ _ _ _ _ _ => rfl) (S.k_le ℓ X M)
    (wholeLawful (S.whole X M) _ _ _ (S.outer X M)) fun _ => rfl
theorem coded_costs (o) : (S.coded ℓ X M W₀).Costs o 1 2 0 0 :=
  ⟨fun _ _ => ⟨Bool.toNat_le _, fun _ => trivial⟩, fun s => ⟨(Bool.toNat_le _).trans (by omega), fun _ => ⟨by
    have := Bool.toNat_le (o (.inl none)); have := Bool.toNat_le (o (.inl (some s.x))); omega, fun _ => trivial⟩⟩,
    fun _ _ _ => trivial, fun _ => trivial⟩
end Setup

theorem codedShared_of (H : CodedHides) : CodedShared := fun S ℓ X M Y _ _ _ W₀ L o a h q n small hY hL => by
  intro R P E nv ext zk
  have st : ∀ B, stray R.T B = 0 := tableExact _ _ _
  have tw : ∀ B, L.twins B = 0 := fun B => (congrArg (R.T.twins · B) hL).trans (table_twins _ B)
  have cY : (Fintype.card Y : ℝ) = 2 ^ 256 := by rw [hY, Nat.cast_pow, Nat.cast_ofNat]
  have none₁ : ∀ g, (R.T.root g).prog.Calls (fun _ => false) 0 := fun _ => .none _ _
  have none₂ : ∀ l v, (L.path l v).prog.Calls (fun _ => false) 0 := fun _ _ => .none _ _
  refine ⟨fun A f => ?_, fun U => ⟨fun A f ring => f.gap_le (fun pk => leaves_mono (ring pk) fun c e => hL ▸ spelled_some e)
    (S.coded_lawful ℓ X M W₀) ((asconComplete S X M small.exact small.basis).2 ℓ), fun hn => ?_⟩⟩
  · intro B
    have e : R.Γ.simExt R.env (R.extR (.pure ()) B) ≤ ext (h + n * nv) := by
      simpa using codedExtracts S ℓ X M _ W₀ small _ h 0 n ((reductionsProper _ _ _ _ _ _ _ R).1 _ B)
        (R.extR_fits _ (f.owner (c := S.N) fun _ _ _ => List.length_ofFn.le))
    have k := sharedUnique _ _ X M _ Y R L A
    exact ⟨fun plain => (k.1 plain).trans (by rw [st]; linarith), k.2.trans (by rw [st]; linarith)⟩
  intro forge
  obtain ⟨law, hide⟩ := H S ℓ X M W₀ small
  have p := (reductionsProper _ _ _ _ _ Y Unit R).2 U
  have u : (U : ℝ) * Fintype.card KeyBits / Fintype.card Block = U / 2 ^ 160 := by
    rw [cards.1, cards.2, show (2 : ℝ) ^ 320 = 2 ^ 160 * 2 ^ 160 by rw [← pow_add], mul_div_mul_right _ _ (by positivity)]
  have two : (2 : ℝ) * 2 ^ 256 = 2 ^ 257 := by rw [← pow_succ']
  have fg : ∀ (B : R.Forger U Y) a', B.Fits (fun _ => false) a' h n n (q + n) → R.forgeErrors B (q + n) ≤ forge B := fun B _ b => by
    have h1 := hide _ _ _ (p.1 _) (zkR_fits (judged_fits R.costs_blank.inst R.costs_blank.root law b)) hn
    have h2 := codedExtracts S ℓ X M _ W₀ small _ _ _ _ (p.2 B) (forgeExt_fits b)
    simp only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, ← add_assoc] at h1 h2
    simp only [forgeErrors, st, u, cY, two, Nat.cast_add, forge, zk, ext]
    linarith
  refine ⟨fun d A f => ?_, fun d A f => ?_, fun A f => ?_⟩
  · have := (sharedForge _ _ X M _ Y R L U d q n).1 A f.out f.asks
    rw [tw, add_zero] at this
    exact this.trans (fg _ _ (f.blank.forger none₁ none₂ d))
  · have := (sharedForge _ _ X M _ Y R L U d q n).2 A f.out f.asks
    rw [tw, add_zero, cY, two, cards.1] at this
    linarith [fg _ _ (f.blank.framer none₁ none₂ d)]
  · intro B
    have b := f.blank.values none₁ none₂
    have h1 := hide _ _ _ (p.1 B) (zkR_fits b) hn
    have h2 := hide _ _ _ (p.1 _) (zkR_fits (flip_fits b)) hn
    have := blinds _ _ X M _ Y R L U A q n f.out f.asks
    rw [u, cY, cards.2] at this
    have m : max (R.twoErrors B) (R.twoErrors (R.flip B)) ≤ zk h + max (prf R.F (R.prfR B)) (prf R.F (R.prfR (R.flip B))) :=
      max_le (add_le_add h1 (le_max_left ..)) (add_le_add h2 (le_max_right ..))
    rw [add_mul, add_div]; linarith
theorem codedShared : CodedShared := codedShared_of codedHides
theorem codedCalls : CodedCalls := fun S ℓ X M Y _ _ _ W₀ L o a h q n ht => by
  intro R o'
  have c := S.coded_costs ℓ X M W₀ o
  have l := S.coded_lawful ℓ X M W₀
  have hp : R.PathCost o 0 := fun _ _ _ => trivial
  refine ⟨fun A f => ?_, fun U => ?_⟩
  · have k := anyKeyCounts _ _ _ _ _ _ _ R (.pure ()) _ o 1 2 0 0 a h q 0 n S.N c (f.owner fun _ _ _ => List.length_ofFn.le)
    exact ⟨k.2.2.1.mono (le_of_eq (by ring)), k.2.2.2.2.2.mono (by omega)⟩
  intro Forge
  have fg : ∀ B : R.Forger U Y, B.Fits o a h n n (q + n) → Forge B := fun B b =>
    have k := forgeCounts _ _ _ _ _ _ R U B o 1 2 0 0 0 _ _ _ _ a h n n _ c hp l b
    ⟨k.2.2.2.2.1.mono (by omega), k.2.2.2.2.2.mono (by omega)⟩
  refine ⟨fun d A f => fg _ (f.forger c.root ht d), fun d A f => ⟨fg _ (f.framer c.root ht d), ?_⟩, fun A f B hB => ?_⟩
  · exact ((playedCounts _ _ _ _ _ Y R L U o 1 2 0 0 0 a h q n 0 0 c ht).2.2.1 A fun pk =>
      ⟨(f.world pk).of_le fun x => by rcases x with ((_ | _) | _) | _ <;> exact id, f.asks pk⟩).mono (by omega)
  · have b : B.Fits o a h n n := by
      have := f.values c.root ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
      rcases hB with rfl | rfl
      exacts [this, flip_fits this]
    exact (secretCounts _ _ _ _ _ R U B o 1 2 0 0 0 _ _ _ _ a h n n c hp l b).2.2.1.mono (by omega)
end Vrf.Ring

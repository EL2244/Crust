import PossessionWithoutSigner
/-! The compiled form in which the last message omits what the verifier derives (fx), and parsers may read back below a coin point (abs). -/
open Finset Polynomial
namespace AesProofSig
open AesBytes
variable {Pt Ad Dg Out Y : Type} [Fintype Out] [DecidableEq Pt] [DecidableEq Ad] [DecidableEq Dg] [Fintype Y]
namespace Pub
variable {S L P ι X Cj : Type} [Field S] [Fintype S] [Field L] [Fintype L] [Algebra S L] [Fintype P] [DecidableEq P]
  [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X] [Fintype Cj] {n κ a m q η : ℕ} (pb : Pub S L P ι X Y n κ a m q)
  (J : Cj → Finset P) (good : Cj → Prop) {MV : Type} (fx : (Fin n ⊕ Y → L) → (Fin κ → L) → L → MV → L[X])
/-- proto with plain message types: the degree bounds and the other conditions are checked at the end, so that the type of each
message depends on the round only. -/
noncomputable def finPlain (col : P → Fin n → S) (Ps : Finset P) (E : Prop) (a' : Fin n ⊕ Y → L) (ρ : Fin κ → L) (y : L) : Proto :=
  .round MV Cj fun V0 c => let V := fx a' ρ y V0; .done ((V.natDegree ≤ pb.d ∧
      ∑ j, eqv ρ j * pb.rd V j = y - ∑ r, a' (.inr r) * ∑ j, eqv ρ j * pb.pubv r j) ∧ good c ∧ (∀ p ∈ J c, p ∈ Ps ∧
      V.eval (algebraMap S L (pb.x p)) = ∑ w, a' (.inl w) * algebraMap S L (col p w)) ∧ E)
noncomputable def protoMasked (D : Finset P) (col : P → Fin n → S) (mask : P → Fin η → S)
    (E : (Fin (η + n - 1) → S) → (Fin η → S[X]) → Prop) : Proto :=
  .round Unit (Fin (η + n - 1) → S) fun _ g => .round (Fin η → S[X]) ((Fin m → L) × (Fin a → L)) fun R τ =>
    pb.mid (pb.finPlain J good fx col (pass pb.x D col mask g R) ((∀ i, (R i).natDegree ≤ pb.d) ∧ E g R)) τ
theorem rbrPub {eJ} (hJ : ∀ A : Finset P, A.card ≤ pb.d → pr (fun c => good c ∧ J c ⊆ A) ≤ eJ) (hx : Function.Injective pb.x)
    (hh : Function.Injective pb.hp) (hq : Fintype.card ι = q + 1) (D : Finset P) (col : P → Fin n → S) (mask : P → Fin η → S)
    (E) (hE : ∀ g R, E g R → ¬ pb.Rel (extr pb.x D col mask g R)) :
    Doomed (pb.protoMasked J good fx D col mask E) (pb.errs η eJ) := by
  have h0 : 0 ≤ eJ := (pr_nonneg _).trans (hJ ∅ (by simp))
  refine Doomed.round (fun _ g => _) (fun _ => test_count pb.x D col mask hx pb.d) fun _ g hg R => ?_
  by_cases e : (∀ i, (R i).natDegree ≤ pb.d) ∧ E g R
  swap
  · refine (pr_false fun τ h => h (pb.mid_keep (fun _ _ _ => ?_) τ)).le.trans (by positivity)
    exact Doomed.keep h0 fun _ _ w => e w.2.2.2
  refine pb.mid_sound hh hq _ (hE _ _ e.2) fun a' ρ y h V0 => ?_
  let V := fx a' ρ y V0
  have := pb.fin_sound hJ hx col (pass pb.x D col mask g R) ((∀ i, (R i).natDegree ≤ pb.d) ∧ E g R) _
    (fun w => by_contra fun z => hg ⟨R, e.1, w, z⟩) (fun p hp w => extr_eval _ _ _ _ hx _ _ _ hp) a' ρ y h
  by_cases v : V.natDegree ≤ pb.d ∧ ∑ j, eqv ρ j * pb.rd V j = y - ∑ r, a' (.inr r) * ∑ j, eqv ρ j * pb.pubv r j
  · exact (pr_mono fun c a b => a fun w => b w.2).trans (this ⟨V, v⟩)
  · exact (pr_false fun c a => a fun w => v w.1).le.trans h0
theorem dvMasked (D col mask E) {k} (h1 : Fintype.card (Fin (η + n - 1) → S) ∣ k) (h2 : Fintype.card ((Fin m → L) × (Fin a → L)) ∣ k)
    (h3 : Fintype.card (L × (Cube a ⊕ X → L)) ∣ k) (h4 : Fintype.card Cj ∣ k) : Dv k (pb.protoMasked (η := η) J good fx D col mask E) :=
  ⟨h1, fun _ _ => ⟨h2, fun _ _ => pb.dv_mid h3 _ (fun _ _ _ => by exact ⟨h4, fun _ _ => trivial⟩) _⟩⟩
end Pub

/-- Event: the log holds a chain of coin points that parses (each message from its own point, the statement from
the first) to a transcript with zero test bits and good J, and for each queried place a path of calls from the
first coin point to a leaf whose column meets both checks; and the key extracted from the table that the log
gives is no preimage. Its chance is at most Q/2^128 + C(Q,2)/2^256. -/
theorem ls_calls (F : Fmt Pt Ad Dg Out) (hd : ∀ h, pr (fun o => F.dg o = h) ≤ 1 / 2 ^ 256)
    (N l hb g1 g : ℕ) (e : Fin N ↪ Fin (2 ^ hb))
    (set : (N, l, hb, g1, g) = (3328, 15, 12, 10, 6) ∨ (N, l, hb, g1, g) = (1024, 20, 10, 0, 9))
    (pb : Pt → Pub K LL (Fin N) (Fin 4) Unit Y 18 3 2 5 3) (ly : Layout (Fin 4) 18 3 2 5) (q : Pt → ℕ → B)
    (hc : ∀ b, Compiles (pb b) ly (q b) ∧ (pb b).n1 = 2 ∧ (pb b).n2 = 3 ∧
      (pb b).d = 8 + l - 1 ∧ Function.Injective (pb b).x ∧ Function.Injective (pb b).hp)
    (tp : Fin N → Ad × List Ad) (lc : Pt → Option ((Fin 18 → K) × (Fin 5 → K)))
    {MV : Type} (fx : Pt → (Fin 18 ⊕ Y → LL) → (Fin 3 → LL) → LL → MV → LL[X])
    (ps : (M : Type) → ℕ → Pt × (Ad → RT Pt Ad Out) → Option M) (rs : (C : Type) → ℕ → Option ((Out → C) ⊕ C))
    (hr : ∀ (C : Type) [Fintype C] i, Fintype.card C ∣ 2 ^ 10 * 2 ^ 1408 → ∃ r, rs C i = some r ∧
      r.elim (fun f => ∀ P, pr (fun o => P (f o)) ≤ pr P) fun c0 => ∀ c, c = c0) (Q) (A : Alg Pt Out Q) :
    A.val (fun lg => ¬ F.Uniq lg ∨ ∃ z cs, z ∈ lg ∧ F.Chain lg z cs ∧
      let x0 := (cs.getLastD z).1
      let tab := readTab tp lc (F.back lg x0)
      ∃ (G : Fin (5 + 18 - 1) → K) (R : Fin 5 → K[X]), ∃ τ md a' ρ y, ∃ (V0 : MV) (c : Fin l → Fin (2 ^ hb)), let V := fx x0 a' ρ y V0
        (∀ i, (R i).natDegree ≤ (pb x0).d) ∧ (V.natDegree ≤ (pb x0).d ∧
          ∑ j, eqv ρ j * (pb x0).rd V j = y - ∑ r, a' (Sum.inr r) * ∑ j, eqv ρ j * (pb x0).pubv r j) ∧
        (∀ fn tl, Acc (fn a' ρ y) tl → Acc ((pb x0).mid fn τ) (md ++ tl)) ∧
        Mt ps rs 0 (grl [g1, 3, 3, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, g]
          (mc () G :: mc R τ :: (md ++ [mc V0 c]))) ((z :: cs).reverse.map fun d => ((d.1, F.back lg d.1), d.2)) ∧
        Function.Injective c ∧ (∀ i, ∃ p d ds cm, e p = c i ∧ F.Links lg x0 (d :: ds) ∧
          tp p = (F.ad d.1, ds.map fun e => F.ad e.1) ∧ lc (ds.getLastD d).1 = some cm ∧
          (∀ i, (R i).eval ((pb x0).x p) = cm.2 i + hank G cm.1 i) ∧
          V.eval (algebraMap K LL ((pb x0).x p)) = ∑ w, a' (.inl w) * algebraMap K LL (cm.1 w)) ∧
        ¬ ∀ i < 32, pk (key (q x0) (ly.wire (pb x0).d (extr (pb x0).x (univ.filter fun p => (tab p).isSome)
          (fun p => ((tab p).getD 0).1) (fun p => ((tab p).getD 0).2) G R))) i = q x0 i) []
      ≤ Q * (1 / 2 ^ 128) + Q.choose 2 * (1 / 2 ^ 256) := by
  let P := fun b : Pt × (Ad → RT Pt Ad Out) =>
    let D := univ.filter fun p => (readTab tp lc b.2 p).isSome
    let col := fun p => ((readTab tp lc b.2 p).getD 0).1
    let mask := fun p => ((readTab tp lc b.2 p).getD 0).2
    ((pb b.1).protoMasked (fun c : Fin l → Fin (2 ^ hb) => univ.filter fun p => ∃ i, e p = c i)
      (fun c => Function.Injective c ∧ ∀ i, ∃ p, e p = c i) (fx b.1) D col mask fun G R =>
        ¬ ∀ i < 32, pk (key (q b.1) (ly.wire (pb b.1).d (extr (pb b.1).x D col mask G R))) i = q b.1 i).gr
      [g1, 3, 3, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, g]
  have dm : ∀ b, Doomed (P b) (List.replicate 20 (1 / 2 ^ 128)) := fun b => by
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hc b.1
    refine Doomed.mono _ _ _ ?a (Doomed.gr _ _ _ ?b ((pb b.1).rbrPub _ _ _
      (eJ := ((pb b.1).d.descFactorial l : ℚ) / (Fintype.card (Fin (2 ^ hb)) : ℚ) ^ l)
      (fun A hA => (pr_mono fun c h => ⟨h.1.1, fun i => ?c⟩).trans (pr_tuple l _ (A.map e) (by simpa using hA)))
      h4 h5 (by simp) _ _ _ _ fun G R hE rel => hE fun i hi => ?d))
    case a =>
      simp only [Pub.errs, Pub.backErrs, h1, h2, h3, card_K, card_L, Fintype.card_fin]
      rcases set with s | s <;> simp only [Prod.mk.injEq] at s <;> obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := s <;>
        rw [Nat.choose_eq_descFactorial_div_factorial] <;> decide +kernel
    case b => simp [Pub.errs, Pub.backErrs, h1, h2]
    case c =>
      obtain ⟨p, hp⟩ := h.1.2 i
      exact mem_map.2 ⟨p, h.2 (mem_filter.2 ⟨mem_univ _, i, hp⟩), hp⟩
    case d =>
      have := sat_key _ _ ((rel_iff h0 _).1 rel)
      unfold pk
      split_ifs with c
      · exact (this i c).1
      · rw [(this (i - 16) (by omega)).2, show 16 + (i - 16) = i by omega]
  have dv : ∀ b, Dv (2 ^ 10 * 2 ^ 1408) (P b) := fun b => by
    have s : g1 ≤ 10 ∧ g ≤ 10 ∧ hb * l ≤ 1408 := by
      rcases set with s | s <;> simp only [Prod.mk.injEq] at s <;> obtain ⟨_, rfl, rfl, rfl, rfl⟩ := s <;> omega
    refine Dv.gr _ _ (by simp [s.1, s.2.1]) (Pub.dvMasked _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_) <;>
      simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool, Fintype.card_unit,
        card_K, card_L, ← pow_mul, ← pow_add] <;> exact pow_dvd_pow 2 (by omega)
  choose enc fair uses using fun b => uses_fair ps rs hr (P b) 0 (dv b)
  refine (Alg.val_mono (fun lg hw => ?_) A []).trans
    (F.rom (fun b => flat (P b) (enc b)) (by positivity) (by positivity) hd
      (fun b => flat_doomed (by positivity) (by norm_num) _ _ 20 (fair b) (dm b)) A)
  by_cases u : F.Uniq lg
  swap
  · exact .inl u
  obtain ⟨z, cs, m, ch, G, R, τ, md, a', ρ, y, V, c, dR, dV, h1, h2, h3, h4, h5⟩ := hw.resolve_left (not_not.2 u)
  refine .inr ⟨z, m, ?_⟩
  rw [F.post_chain _ u cs z ch, ← List.foldl_reverse]
  have := acc_flat _ rs (Acc.gr (.round (.round (h1 _ _ (.round (.done ⟨dV, ⟨h3, fun i => let ⟨p, _, _, _, a, _⟩ := h4 i; ⟨p, a⟩⟩,
    fun p hp => ?a, dR, h5⟩))))) _) 0 (enc ((cs.getLastD z).1, F.back lg (cs.getLastD z).1)) _ (uses _) h2
  swap
  · rwa [List.foldl_map] at this
  obtain ⟨i, hi⟩ := (mem_filter.1 hp).2
  obtain ⟨p', d, ds, cm, a, k, t, r, chk⟩ := h4 i
  obtain rfl : p' = p := e.injective (a.trans hi.symm)
  have t' : readTab tp lc (F.back lg (cs.getLastD z).1) p' = some cm := by simp only [readTab, t, F.links_read u ds _ d k, r]
  refine ⟨(@mem_filter _ _ (_) _ _).2 ⟨by simp only [mem_filter, mem_univ, t', Option.isSome_some, and_self], ?_⟩, ?_⟩ <;>
    simp only [t', Option.getD_some]
  exacts [chk.1, chk.2]

end AesProofSig
#print axioms AesProofSig.ls_calls

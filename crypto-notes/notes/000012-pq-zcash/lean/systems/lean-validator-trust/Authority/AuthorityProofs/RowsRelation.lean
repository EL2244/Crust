import Authority.AuthorityProofs.CensusRelation
/-! Rows = the whole relation. -/
open Finset Polynomial
set_option linter.deprecated false
namespace ByteValidator
structure Tables.CenFacts (T : Tables) (hm : Str) (m) : Prop where
  g : T.gate8 0 = true ∧ T.gate8 1 = true
  f : ∀ f ∈ factsSeat, T.xhas m f = true
  pl : ∀ d < 5, T.yhas m (placeF d) = true
  aes : ∀ i < 16, (∀ r < 13, ∀ f ∈ keyF r i, T.bhas m f = true) ∧ ∀ j < 7, T.bhas m (fstF j i) = true ∧ ∀ r < 14, T.bhas m (rndF r j i) = true
  pc : ∀ j < 7, ∀ b < 128, T.yhas m (pcF (hmM hm j) j b) = true
theorem Tables.cenFacts_of {T : Tables} {hm} (h : T.censusFacts hm = true) : ∃ m, T.CenFacts hm m := by
  rw [censusFacts] at h
  generalize T.cands = m at h
  simp only [Bool.and_eq_true, nat_all, List.all_eq_true] at h
  exact ⟨m, h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
theorem port_ok {ν po hm} (h1 : ν .one 0 = 1) (hp : ν .port = tb po) (G : ∀ n < 30, ∀ z < 64, bv ν (lnB n (512 + z)) = inv8 (bv ν (lnB n z)))
    (F : ∀ i < 16, (∀ r < 13, ∀ f ∈ keyF r i, Zb ν f) ∧ ∀ j < 7, Zb ν (fstF j i) ∧ ∀ r < 14, Zb ν (rndF r j i))
    (P : ∀ j < 7, ∀ b < 128, ev ν (pcF (hmM hm j) j b) = 0) : le 112 (po / 2 ^ 13568) = lk hm (seat ν).k (seat ν).Y := by
  rw [le_bs, ← hp, bs_words _ _ 7, lk]
  exact List.flatMap_congr fun j m => have l := List.mem_range.mp m; word_ok h1 G (fun i a => (F i a).1) l (fun i a => (F i a).2 j l) (P j l)
/-- **Rows = the whole relation.** -/
theorem rowsWhole : RowsRelCensus := by
  intro T k c x po w hm cen cen2 fit pid hK W
  have C := Tables.cen_of cen
  obtain ⟨m, X, R⟩ := C.X
  obtain ⟨m', D⟩ := Tables.cenFacts_of cen2
  have X := fun f m => Tables.xhas_ok W 0 0 (X f m)
  refine ⟨_, _, rel2 (ν := T.nu x po w 0 0) (pubs_ok fit pid) (Tables.boxes C W) (Tables.ands C W) (pubs2_ok fit) (rel' (pubs_ok fit pid) (Tables.boxes C W)
    (Tables.ands C W) X rfl (fun p h a i s => _root_.funext fun n => by simp [Tables.nu, p]) fun j l f lf lb A B lA lB eA eB => ?_)
    (fun f m => X f (by simp only [List.mem_append, m, or_true])) (fun f m => Tables.xhas_ok W 0 0 (D.f f m)) (fun d l => Tables.yhas_ok W (D.pl d l))
    (port_ok rfl rfl (Tables.gates_ok W C D.g.1 D.g.2) (fun i l => ⟨fun r a f b => Tables.bhas_ok W ((D.aes i l).1 r a f b), fun j a =>
      ⟨Tables.bhas_ok W ((D.aes i l).2 j a).1, fun r b => Tables.bhas_ok W (((D.aes i l).2 j a).2 r b)⟩⟩) fun j a b l => Tables.yhas_ok W (D.pc j a b l))⟩
  have ek : x.e ≤ x.K ∧ x.K < 1023 ∧ x.recs.length = x.e := ⟨fit.1.2.1, fit.1.1, fit.1.2.2.2.2.2.2.2.2.2.2.2⟩
  obtain ⟨q, q1, q2, q3, i, -, q4⟩ := Tables.reads_ok C W (R j l f (by omega)) (fun i => by rw [Tables.tw, if_pos lf]) (by omega) lb lA lB eA eB
  refine ⟨q, q1, q2, q3, _, ?_, q4⟩
  by_cases t : i < ntops (x.recs.getD f [])
  · have := fit.2.2 (x.recs.getD f []) (by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)
    exact .inl ⟨i, t, by rw [if_pos t]; exact bs_val (by simp only [topAt, List.length_take, List.length_drop]; omega)⟩
  · exact .inr (by rw [if_neg t]; exact bs_val (padN_len' _))
end ByteValidator
#print axioms ByteValidator.rowsWhole

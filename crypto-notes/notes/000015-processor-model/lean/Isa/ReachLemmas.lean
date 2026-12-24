import Isa.Reach
import Isa.AbiLayout
import Isa.Sym.AppSound
/-! # Rules for `Reach` -/
namespace Isa
open Core X86 Sym Abi

variable {env : Env} {p : Program} {c0 c : Contract} {β : Nat → W} {s : State} {nD n : Nat} {μ : BaseMap}
  {rs : List Region} {al : List (Nat × Nat × Nat)}

theorem Mods.refl (β ws m) : Mods β ws m m := fun _ => Or.inl rfl

theorem Mods.trans {ws m1 m2 m3} (h1 : Mods β ws m1 m2) (h2 : Mods β ws m2 m3) : Mods β ws m1 m3 := fun a => by
  rcases h2 a with h | h
  · rw [h]; exact h1 a
  · exact Or.inr h

/-- Each region of `ws` lies in one of `ws'`. -/
def Inside (ws ws' : List Region) : Prop := ∀ r ∈ ws, ∃ r' ∈ ws', r'.base = r.base ∧ r'.lo ≤ r.lo ∧ r.hi ≤ r'.hi

theorem Mods.mono {ws ws' m m'} (h : Mods β ws m m') (hi : Inside ws ws') : Mods β ws' m m' := fun a => by
  rcases h a with h | ⟨r, hr, o, h1, h2, h3⟩
  · exact Or.inl h
  · obtain ⟨r', hr', e, l1, l2⟩ := hi r hr
    exact Or.inr ⟨r', hr', o, by omega, by omega, by rw [e]; exact h3⟩

theorem Reach.done {Q : State → Prop} (h : Q s) : Reach env p c0 β s Q :=
  fun _ => ⟨0, s, [], rfl, by simp, ⟨Mods.refl _ _ _, fun _ _ => rfl⟩, h⟩

theorem Reach.bind {Q R : State → Prop} (h : Reach env p c0 β s Q) (k : ∀ s', Q s' → Reach env p c0 β s' R) :
    Reach env p c0 β s R := fun u => by
  obtain ⟨n, s1, t1, r1, a1, m1, q⟩ := h u
  obtain ⟨n2, s2, t2, r2, a2, m2, q2⟩ := k s1 q (fun t => u (t + n))
  refine ⟨n + n2, s2, t1 ++ t2, run_append env n n2 u s s1 s2 t1 t2 r1 r2, fun e he => ?_, ⟨m1.1.trans m2.1, fun l h => (m2.2 l h).trans (m1.2 l h)⟩, q2⟩
  rcases List.mem_append.1 he with h | h
  · exact a1 e h
  · exact a2 e h

theorem Reach.mono {Q R : State → Prop} (h : Reach env p c0 β s Q) (k : ∀ s', Q s' → R s') : Reach env p c0 β s R :=
  h.bind fun s' q => Reach.done (k s' q)

/-- What has changed on the way may be used. -/
theorem Reach.mods {Q : State → Prop} (h : Reach env p c0 β s Q) :
    Reach env p c0 β s fun s' => Q s' ∧ Mods β c0.writable s.mem s'.mem ∧ ∀ l, Loc.count ≤ l → s'.reg l = s.reg l := fun u => by
  obtain ⟨n, s1, t1, r1, a1, m1, q⟩ := h u
  exact ⟨n, s1, t1, r1, a1, m1, q, m1⟩

/-- A loop with a measure. -/
theorem Reach.loop {I : Nat → State → Prop} {Q : State → Prop}
    (h : ∀ k s, I k s → Reach env p c0 β s fun s' => Q s' ∨ ∃ j, j < k ∧ I j s') :
    ∀ k s, I k s → Reach env p c0 β s Q := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro s hs
    refine (h k s hs).bind fun s' q => ?_
    rcases q with q | ⟨j, hj, q⟩
    · exact Reach.done q
    · exact ih j hj s' q

theorem wd_eq_rd (m : Mem) (b o : Nat) : wd β m b o = rd m β b o 8 := by
  rw [wd, word_eq_rd]; rfl

theorem wd_congr {m m' : Mem} {b o : Nat} (h : ∀ j, j < 8 → m' (addr β b (o + j)) = m (addr β b (o + j))) :
    wd β m' b o = wd β m b o := by
  apply eq_of_bytes
  intro j hj
  rw [wd_eq_rd, wd_eq_rd, byteOf_rd _ _ _ _ _ _ hj (Nat.le_refl _), byteOf_rd _ _ _ _ _ _ hj (Nat.le_refl _), h j hj]

theorem wd_of_bytes {m : Mem} {b o : Nat} {w : W} (h : ∀ j, j < 8 → m (addr β b (o + j)) = byteOf [w] j) :
    wd β m b o = w := by
  apply eq_of_bytes
  intro j hj
  rw [wd_eq_rd, byteOf_rd _ _ _ _ _ _ hj (Nat.le_refl _), h j hj]

/-- The bytes `lo .. hi-1` of base `b` lie in one of the regions. -/
def Covered (rs : List Region) (b lo hi : Nat) : Prop := ∃ r ∈ rs, r.base = b ∧ r.lo ≤ lo ∧ hi ≤ r.hi

/-- They share no byte with any of the regions. -/
def Clear (ws : List Region) (b lo hi : Nat) : Prop := ∀ r ∈ ws, r.base ≠ b ∨ r.hi ≤ lo ∨ hi ≤ r.lo

theorem Outer.byte_frame (O : Outer env p c0 β nD rs al) {ws m m'} (h : Mods β ws m m') (hw : Inside ws c0.writable)
    {b lo hi o : Nat} (hc : Covered (c0.all p) b lo hi) (hd : Clear ws b lo hi) (h1 : lo ≤ o) (h2 : o < hi) :
    m' (addr β b o) = m (addr β b o) := by
  rcases h (addr β b o) with e | ⟨r, hr, o', l1, l2, e⟩
  · exact e
  · exfalso
    obtain ⟨x, hx, xb, x1, x2⟩ := hw r hr
    obtain ⟨y, hy, yb, y1, y2⟩ := hc
    simp only [Contract.writable, List.mem_filter] at hx
    have := O.layout.lay.addr_inj (List.mem_append_right _ hx.1) hy hx.2 (b := r.base) (o := o') (b' := b) (o' := o)
      ⟨xb, by omega, by omega⟩ ⟨yb, by omega, by omega⟩ e.symm
    rcases hd r hr with d | d | d <;> omega

theorem Covered.outer (O : Outer env p c0 β nD rs al) {b lo hi} (h : Covered rs b lo hi) : Covered (c0.all p) b lo hi :=
  let ⟨r, hr, x⟩ := h; ⟨r, O.sub r hr, x⟩

/-- A word that lies apart from what was written keeps its value. -/
theorem Outer.wd_frame (O : Outer env p c0 β nD rs al) {ws m m'} (h : Mods β ws m m') (hw : Inside ws c0.writable)
    {b o : Nat} (hc : Covered rs b o (o + 8)) (hd : Clear ws b o (o + 8)) : wd β m' b o = wd β m b o :=
  wd_congr fun _ hj => O.byte_frame h hw (hc.outer O) hd (by omega) (by omega)

theorem Outer.wds_frame (O : Outer env p c0 β nD rs al) {ws m m'} (h : Mods β ws m m') (hw : Inside ws c0.writable)
    {b o n : Nat} (hc : Covered rs b o (o + 8 * n)) (hd : Clear ws b o (o + 8 * n)) : wds β m' b o n = wds β m b o n :=
  List.map_inj_left.2 fun k hk => by
    have := List.mem_range.1 hk
    exact wd_congr fun _ hj => O.byte_frame h hw (hc.outer O) hd (by omega) (by omega)

theorem Outer.dataIn (O : Outer env p c0 β nD rs al) {m m'} (h : Mods β c0.writable m m') (hd : DataIn p β m) :
    DataIn p β m' := fun j d hj o ho => by
  rw [← hd j d hj o ho]
  refine O.byte_frame (lo := 0) (hi := d.size) h (fun r hr => ⟨r, hr, rfl, Nat.le_refl _, Nat.le_refl _⟩)
    ⟨_, List.mem_append_left _ (Abi.dataRegions_mem (k := 0) hj), by simp, by simp, by simp⟩ (fun r hr => Or.inl ?_) (by omega) ho
  have := O.own r (List.mem_filter.1 hr).1
  have := lt_of_getElem? hj
  have := O.count
  omega

/-- A word of a data block. -/
theorem wd_data {m : Mem} (hd : DataIn p β m) {j k : Nat} {d : Data} (hj : p.data[j]? = some d) (hk : 8 * k + 8 ≤ d.size) :
    wd β m j (8 * k) = d.words.getD k 0 :=
  wd_of_bytes fun i hi => by
    rw [hd j d hj _ (by omega), byteOf_cell]
    congr 2
    · congr 1; omega
    · omega

theorem Outer.layoutOk (O : Outer env p c0 β nD rs al) (h : fits nD rs al c.regions c.aligns μ = true) :
    layoutOk p c0 c μ = true := by
  have e := O.count
  subst e
  simp only [fits, Sym.layoutOk, Bool.and_eq_true, List.all_eq_true] at h ⊢
  refine ⟨⟨fun r hr => ?_, h.1.2⟩, fun a ha => ?_⟩
  · have := h.1.1 r hr
    unfold regionIn at this ⊢
    split at this
    · simp only [Bool.and_eq_true] at this ⊢
      obtain ⟨x, hx, a⟩ := accOk_iff.1 this.2
      exact ⟨this.1, accOk_iff.2 ⟨x, O.sub x hx, a⟩⟩
    · cases this
  · have := h.2 a ha
    unfold alignIn at this ⊢
    split at this
    · simp only [Bool.and_eq_true, List.any_eq_true] at this ⊢
      obtain ⟨h1, x, hx, a⟩ := this
      exact ⟨h1, x, O.subAl x hx, a⟩
    · cases this

theorem Val.at_iff {x y v w} : Val.At env nD μ β x y v w ↔ Val.Is env (μ.β nD β) x y v w := by
  cases v with
  | ptr b o =>
    simp only [Val.At, Val.Is, BaseMap.β]
    cases μ.get nD b with
    | none => simp
    | some e => simp only [← addr_add]; simp
  | _ => exact Iff.rfl

theorem image_inside (O : Outer env p c0 β nD rs al) (h : Sym.layoutOk p c0 c μ = true) :
    Inside (c.image nD μ) c0.writable := fun r hr => by
  have e := O.count
  subst e
  simp only [Contract.image, Contract.writable, List.mem_filterMap, List.mem_filter] at hr
  obtain ⟨x, ⟨hx, xw⟩, e⟩ := hr
  obtain ⟨b', d, hg, _, _, _, _, y, hy, yb, y1, y2, yw⟩ := layoutOk_image h (List.mem_append_right _ hx)
  simp only [BaseMap.region, hg, Option.some.injEq] at e
  subst e
  exact ⟨y, List.mem_filter.2 ⟨writable_mem hy (yw xw), yw xw⟩, yb, y1, y2⟩

/-- The inputs of the inner contract as they lie in the state. -/
def Contract.ins (c : Contract) (nD : Nat) (μ : BaseMap) (β : Nat → W) (s : State) : List W :=
  c.inPlaces.map (placeVal nD μ β s)

/-- Applying a contract whose bases lie at any offsets in the outer regions. -/
theorem Reach.apply {P R} (O : Outer env p c0 β nD rs al) (V : ValidR env p c P R) (n : Nat) (μ : BaseMap)
    (tidy : c.tidy nD n = true) (hf : fits nD rs al c.regions c.aligns μ = true)
    (rip : s.rip = env.sym (.code c.entry)) (data : DataIn p β s.mem)
    (fixed : ∀ e ∈ c.fixed, e.2.At env nD μ β (c.ins nD μ β s) [] (placeVal nD μ β s e.1))
    (hP : P (c.ins nD μ β s)) :
    Reach env p c0 β s fun s' => DataIn p β s'.mem ∧ Inside (c.image nD μ) c0.writable ∧
      ∃ y, R (c.ins nD μ β s) y ∧ After env nD n c μ β (c.ins nD μ β s) y s s' := fun u => by
  have L := O.layoutOk hf
  have I := image_inside O L
  have e := O.count
  subst e
  simp only [Contract.tidy, Bool.and_eq_true, List.all_eq_true] at tidy
  obtain ⟨⟨⟨⟨t1, t2⟩, t3⟩, t4⟩, t5⟩ := tidy
  have found : ∀ r ∈ c.regions, ∃ b' d, μ.get p.data.length r.base = some (b', d) := fun r hr =>
    let ⟨b', d, hg, _⟩ := layoutOk_image L (List.mem_append_right _ hr); ⟨b', d, hg⟩
  have pre : c.Pre env p (μ.β p.data.length β) (c.ins p.data.length μ β s) s := by
    refine ⟨rip, μ.dataIn data, fun e he => ?_⟩
    have val : e.2.Is env (μ.β p.data.length β) (c.ins p.data.length μ β s) [] (placeVal p.data.length μ β s e.1) := by
      cases hv : e.2.inp? with
      | none => exact Val.at_iff.1 (fixed e (List.mem_filter.2 ⟨he, by simp [hv]⟩))
      | some i =>
        obtain ⟨pl, v⟩ := e
        cases v <;> simp only [Val.inp?, reduceCtorEq, Option.some.injEq] at hv
        subst hv
        have := t1 _ he
        simp only [beq_iff_eq] at this
        simp [Val.Is, Contract.ins, List.getD_eq_getElem?_getD, this]
    obtain ⟨pl, v⟩ := e
    cases pl with
    | reg l => exact val
    | cell b k =>
      refine ⟨_, val, fun r _ j hj _ => ?_⟩
      have := t3 _ he
      simp only [List.any_eq_true, beq_iff_eq] at this
      obtain ⟨x, hx, rfl⟩ := this
      obtain ⟨b', d, hg⟩ := found x hx
      simp only [placeVal, hg]
      rw [wd_eq_rd, byteOf_rd _ _ _ _ _ _ hj (Nat.le_refl _), BaseMap.addr_β hg, Nat.add_assoc]
  obtain ⟨k, s', tr, y, hr, post, hR, safe⟩ := V _ _ s u (layoutOk_sound L O.layout) pre hP
  have mods : Mods β (c.image p.data.length μ) s.mem s'.mem := fun a => by
    rcases post.mem a with h | ⟨r, hr, hw, o, ho, ea, _⟩
    · exact Or.inl h
    · obtain ⟨b', d, hg⟩ := found r hr
      refine Or.inr ⟨⟨b', d + r.lo, d + r.hi, r.w⟩, ?_, d + o, ?_, ?_, ?_⟩
      · exact List.mem_filterMap.2 ⟨r, List.mem_filter.2 ⟨hr, hw⟩, by simp [BaseMap.region, hg]⟩
      · have := ho.2.1; simp only; omega
      · have := ho.2.2; simp only; omega
      · rw [ea, BaseMap.addr_β hg]
  have val : ∀ e ∈ c.post, e.2.Is env (μ.β p.data.length β) (c.ins p.data.length μ β s) y
      (placeVal p.data.length μ β s' e.1) := fun e he => by
    have h := post.places e he
    obtain ⟨pl, v⟩ := e
    cases pl with
    | reg l => exact h
    | cell b k =>
      have := t4 _ he
      simp only [Bool.or_eq_true, beq_iff_eq] at this
      rcases this with rfl | this
      · trivial
      · obtain ⟨r, hr, rfl, a1, a2, _⟩ := accOk_iff.1 this
        obtain ⟨w, hw, hc⟩ := h
        obtain ⟨b', d, hg⟩ := found r hr
        have : wd β s'.mem b' (d + 8 * k) = w := wd_of_bytes fun j hj => by
          rw [Nat.add_assoc, ← BaseMap.addr_β hg]
          exact hc r (List.mem_append_right _ hr) j hj ⟨rfl, by omega, by omega⟩
        simp only [placeVal, hg, this]
        exact hw
  refine ⟨k, s', tr, hr, fun e he => layoutOk_safe L (safe e he), ⟨mods.mono I, fun l hl => post.regs l fun v hv => absurd
      (of_decide_eq_true (t5.2 l (List.mem_filterMap.2 ⟨_, hv, rfl⟩))) (Nat.not_lt.2 hl)⟩, O.dataIn (mods.mono I) data, I, y, hR,
    Val.at_iff.2 post.rip, ?_, fun e he => Val.at_iff.2 (val e (List.mem_filter.1 he).1), fun l hl => post.regs l fun v hv => hl ?_, mods⟩
  · simp only [Contract.outPlaces, List.map_map]
    refine List.map_inj_left.2 fun j hj => ?_
    have := t2 j hj
    cases hfind : c.post.find? (·.2 == .out j) with
    | none =>
      simp only [List.any_eq_true] at this
      obtain ⟨e, he, h⟩ := this
      exact absurd h (by simpa using List.find?_eq_none.1 hfind e he)
    | some e =>
      have h1 := List.find?_some hfind
      have h2 := val e (List.mem_of_find?_eq_some hfind)
      simp only [beq_iff_eq] at h1
      rw [h1] at h2
      simpa [hfind, Val.Is] using h2
  · exact List.mem_filterMap.2 ⟨_, hv, rfl⟩

theorem Valid.toR {f P} (h : Valid env p c f P) : ValidR env p c P fun x y => y = f x := fun β x s u L pre px => by
  obtain ⟨T, hT⟩ := h
  obtain ⟨n, s', a, b, d⟩ := hT β x s u L pre px
  exact ⟨n, s', _, _, a, b, rfl, d⟩

theorem ValidR.mono {P P' R R'} (h : ValidR env p c P R) (hP : ∀ x, P' x → P x) (hR : ∀ x y, P' x → R x y → R' x y) :
    ValidR env p c P' R' := fun β x s u L pre px => by
  obtain ⟨n, s', tr, y, a, b, r, d⟩ := h β x s u L pre (hP x px)
  exact ⟨n, s', tr, y, a, b, hR x y px r, d⟩

/-- A contract from a proof of `Reach` in its own regions; its postcondition names every cell that may be written. -/
theorem ValidR.of_reach {P R} (own : ∀ r ∈ c.regions, p.data.length ≤ r.base)
    (regs : ∀ l, l < Loc.count → ∃ v, (Place.reg l, v) ∈ c.post)
    (cells : ∀ r ∈ c.writable, ∀ o, r.lo ≤ o → o < r.hi → ∃ v, (Place.cell r.base (o / 8), v) ∈ c.post)
    (h : ∀ β x s, Outer env p c β p.data.length (c.all p) [] → c.Pre env p β x s → P x → Reach env p c β s fun s' =>
      ∃ y, R x y ∧ c.exit.Is env β x y s'.rip ∧ ∀ e ∈ c.post, Place.Is env β (c.all p) x y s' e) :
    ValidR env p c P R := fun β x s u L pre px => by
  obtain ⟨n, s', tr, a, b, ⟨m, hi⟩, y, r, e, pl⟩ := h β x s ⟨L, rfl, fun _ h => h, nofun, own⟩ pre px u
  refine ⟨n, s', tr, y, a, ⟨e, pl, fun l hl => hi l (Nat.le_of_not_lt fun k => ?_), fun ad => ?_⟩, r, b⟩
  · obtain ⟨v, hv⟩ := regs l k; exact hl v hv
  · rcases m ad with q | ⟨r, hr, o, h1, h2, q⟩
    · exact Or.inl q
    · exact Or.inr ⟨r, (List.mem_filter.1 hr).1, (List.mem_filter.1 hr).2, o, ⟨rfl, h1, h2⟩, q, cells r hr o h1 h2⟩

/-- A whole cell is the word there. -/
theorem cellIs_wd {rs : List Region} {m : Mem} {b k : Nat} {w : W} (h : CellIs β rs m b k w) (hc : Covered rs b (8 * k) (8 * k + 8)) :
    wd β m b (8 * k) = w :=
  let ⟨r, hr, e, a1, a2⟩ := hc
  wd_of_bytes fun j hj => h r hr j hj ⟨e, by omega, by omega⟩

theorem wd_cellIs (rs : List Region) (m : Mem) (b k : Nat) : CellIs β rs m b k (wd β m b (8 * k)) := fun _ _ j hj _ => by
  rw [wd_eq_rd, byteOf_rd _ _ _ _ _ _ hj (Nat.le_refl _)]

theorem Outer.less (O : Outer env p c0 β nD rs al) {rs'} (h : ∀ r ∈ rs', r ∈ rs) : Outer env p c0 β nD rs' al :=
  ⟨O.layout, O.count, fun r hr => O.sub r (h r hr), O.subAl, O.own⟩

end Isa

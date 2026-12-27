import Target
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Regularization of claw-free graphs, MathOverflow 478124 by user537146.

Fix a maximal independent set of centers. Each closed neighborhood meets
one or two centers. A vertex seeing two receives those two labels. One
seeing only a receives a and a second label, its palette of centers seen
by single-center vertices in its closed neighborhood. Adjacent vertices
with disjoint center sets have equal palettes, by claw-freeness.

A label occurs at most B = (k+1)^2 times. Make a graph on labels by
joining each vertex's pair, ignoring multiplicities. Complete this graph
to degree B by repeated doubling. In the final graph a vertex consists
of an oriented edge and a copy index. Two distinct vertices are adjacent
if their edges share an endpoint. The two endpoint cliques each have
size 2 B^2 and overlap in 2 B vertices. -/

namespace Claw
open Set
variable {n k : ℕ} {G : SimpleGraph (Fin n)}

def near (G : SimpleGraph (Fin n)) (v : Fin n) : Set (Fin n) :=
  insert v (G.neighborSet v)

lemma near_iff {u v : Fin n} : u ∈ near G v ↔ u = v ∨ G.Adj v u := Iff.rfl

lemma flip {u v : Fin n} (h : u ∈ near G v) : v ∈ near G u :=
  h.elim (fun e => Or.inl e.symm) (fun e => Or.inr e.symm)

lemma near_size (hk : exactMaximum G k) (v : Fin n) : (near G v).ncard ≤ k+1 := by
  rw [near, ncard_insert_of_notMem (by simp)]
  exact Nat.add_le_add_right (hk.1 _) _

def sep (G : SimpleGraph (Fin n)) (s : Set (Fin n)) :=
  ∀ a ∈ s, ∀ b ∈ s, ¬ G.Adj a b

lemma centers (G : SimpleGraph (Fin n)) :
    ∃ s : Set (Fin n), sep G s ∧ ∀ v, (s ∩ near G v).Nonempty := by
  obtain ⟨s,hs,hm⟩ := (Set.toFinite {s | sep G s}).exists_maximal ⟨∅, by simp [sep]⟩
  change sep G s at hs
  refine ⟨s,hs,?_⟩
  intro v
  by_contra h
  have ha (a) (ha : a ∈ s) : ¬G.Adj v a := fun e => h ⟨a,ha,Or.inr e⟩
  have hi : sep G (insert v s) := by
    intro a h₁ b h₂ e
    rcases h₁ with rfl|ha' <;> rcases h₂ with rfl|hb
    · exact e.ne rfl
    · exact ha _ hb e
    · exact ha _ ha' e.symm
    · exact hs _ ha' _ hb e
  exact h ⟨v,hm (y := insert v s) hi (subset_insert _ _) (mem_insert _ _),Or.inl rfl⟩

/-- A claw in the closed neighborhood is also impossible: if a leaf is
the center itself then the two closed neighborhoods already meet. -/
lemma closed (hg : withoutInducedClaw G) {v a b c : Fin n}
    (ha : a ∈ near G v) (hb : b ∈ near G v) (hc : c ∈ near G v) :
    b ∈ near G a ∨ c ∈ near G b ∨ c ∈ near G a := by
  by_contra! h
  simp only [near_iff, not_or] at h
  rcases ha with rfl|ha
  · exact h.1.2 (hb.resolve_left h.1.1)
  rcases hb with rfl|hb
  · exact h.2.1.2 (hc.resolve_left h.2.1.1)
  rcases hc with rfl|hc
  · exact h.2.2.2 ha.symm
  exact (hg v a b c (Ne.symm h.1.1) (Ne.symm h.2.1.1) (Ne.symm h.2.2.1) ha hb hc).elim
    h.1.2 (fun e => e.elim h.2.1.2 h.2.2.2)

abbrev Label (n : ℕ) := Fin n ⊕ Set (Fin n)

variable {s : Set (Fin n)}

def foot (G : SimpleGraph (Fin n)) (s : Set (Fin n)) (x : Fin n) := s ∩ near G x

def palette (G : SimpleGraph (Fin n)) (s : Set (Fin n)) (v : Fin n) :=
  {c | ∃ x ∈ near G v, foot G s x = {c}}

def tag (G : SimpleGraph (Fin n)) (s : Set (Fin n)) (x : Fin n) : Label n → Prop
  | .inl c => c ∈ foot G s x
  | .inr t => (∃ a, foot G s x = {a}) ∧ palette G s x = t

lemma alone {x a : Fin n} (h : foot G s x = {a}) : a ∈ foot G s x := by simp [h]

lemma same {a b : Fin n} (hs : sep G s) (ha : a ∈ s) (hb : b ∈ s)
    (h : b ∈ near G a) : b = a := h.resolve_right (hs a ha b hb)

/-- If adjacent vertices have disjoint sets of centers, each has only one. -/
lemma unique_foot (hg : withoutInducedClaw G) (hs : sep G s) {x y a : Fin n}
    (he : G.Adj x y) (ha : a ∈ foot G s x)
    (hd : ∀ c ∈ foot G s x, c ∉ foot G s y) : foot G s x = {a} := by
  apply Subset.antisymm _ (singleton_subset_iff.mpr ha)
  intro b hb
  rcases closed hg ha.2 hb.2 (show y ∈ near G x from Or.inr he) with h|h|h
  · exact same hs ha.1 hb.1 h
  · exact (hd b hb ⟨hb.1, flip h⟩).elim
  · exact (hd a ha ⟨ha.1, flip h⟩).elim

lemma palette_sub (hg : withoutInducedClaw G) {x y a b : Fin n}
    (he : G.Adj x y) (hx : foot G s x = {a}) (hy : foot G s y = {b}) (hn : a ≠ b) :
    palette G s x ⊆ palette G s y := by
  rintro c ⟨z,hz,hc⟩
  by_cases h : c = a
  · subst c; exact ⟨x, Or.inr he.symm, hx⟩
  have ha := alone hx
  rcases closed hg ha.2 (show y ∈ near G x from Or.inr he) hz with h'|h'|h'
  · have : a ∈ foot G s y := ⟨ha.1,flip h'⟩
    rw [hy] at this
    exact (hn this).elim
  · exact ⟨z,h',hc⟩
  · have : a ∈ foot G s z := ⟨ha.1,flip h'⟩
    rw [hc] at this
    exact (h (Eq.symm this)).elim

lemma share (hg : withoutInducedClaw G) (hs : sep G s)
    (hd : ∀ x, (foot G s x).Nonempty) {x y : Fin n} (he : G.Adj x y) :
    ∃ l, tag G s x l ∧ tag G s y l := by
  by_cases h : ∃ c, c ∈ foot G s x ∧ c ∈ foot G s y
  · obtain ⟨c,hc⟩ := h
    exact ⟨.inl c,hc⟩
  obtain ⟨a,ha⟩ := hd x
  obtain ⟨b,hb⟩ := hd y
  have hn : a ≠ b := by rintro rfl; exact h ⟨a,ha,hb⟩
  have hx := unique_foot hg hs he ha (fun c hc hd' => h ⟨c,hc,hd'⟩)
  have hy := unique_foot hg hs he.symm hb (fun c hc hd' => h ⟨c,hd',hc⟩)
  have ep := Subset.antisymm (palette_sub hg he hx hy hn) (palette_sub hg he.symm hy hx hn.symm)
  exact ⟨.inr (palette G s y),⟨⟨a,hx⟩,ep⟩,⟨⟨b,hy⟩,rfl⟩⟩

lemma two (hg : withoutInducedClaw G) (hs : sep G s)
    (hd : ∀ x, (foot G s x).Nonempty) (x : Fin n) :
    ∃ a b : Label n, a ≠ b ∧ ∀ l, tag G s x l ↔ l = a ∨ l = b := by
  obtain ⟨a,ha⟩ := hd x
  by_cases he : ∃ b ∈ foot G s x, b ≠ a
  · obtain ⟨b,hb,hne⟩ := he
    refine ⟨.inl a,.inl b,by simp [hne.symm],?_⟩
    rintro (c|t)
    · simp only [tag, Sum.inl.injEq]
      constructor
      · intro hc
        rcases closed hg ha.2 hb.2 hc.2 with h|h|h
        · exact (hne (same hs ha.1 hb.1 h)).elim
        · exact Or.inr (same hs hb.1 hc.1 h)
        · exact Or.inl (same hs ha.1 hc.1 h)
      · rintro (rfl|rfl) <;> assumption
    · simp only [tag, reduceCtorEq, or_self, iff_false]
      rintro ⟨⟨d,h⟩,_⟩
      rw [h] at ha hb
      exact hne ((mem_singleton_iff.mp hb).trans (mem_singleton_iff.mp ha).symm)
  · have h : foot G s x = {a} :=
      Subset.antisymm (fun b hb => by
        exact mem_singleton_iff.mpr (by by_contra hne; exact he ⟨b,hb,hne⟩))
        (singleton_subset_iff.mpr ha)
    refine ⟨.inl a,.inr (palette G s x),by simp,?_⟩
    rintro (c|t)
    · simp [tag,h]
    · simp [tag,h,eq_comm]

lemma load_bound (hk : exactMaximum G k) (hd : ∀ x, (foot G s x).Nonempty)
    (l : Label n) : {x | tag G s x l}.ncard ≤ (k+1)^2 := by
  classical
  cases l with
  | inl a =>
    have h : {x | tag G s x (.inl a)} ⊆ near G a := fun _ hx => flip hx.2
    exact (ncard_le_ncard h).trans ((near_size hk a).trans (by nlinarith))
  | inr t =>
    by_cases h : {x | tag G s x (.inr t)}.Nonempty
    · obtain ⟨v,hv⟩ := h
      obtain ⟨_,rfl⟩ := (show (∃ a, foot G s v = {a}) ∧ palette G s v = t from hv)
      choose f hf using hd
      have hsub : palette G s v ⊆ f '' near G v := by
        rintro c ⟨x,hx,he⟩
        have hh := hf x
        rw [he] at hh
        exact ⟨x,hx,hh⟩
      have hsize := (ncard_le_ncard hsub).trans ((ncard_image_le (Set.toFinite _)).trans (near_size hk v))
      let u := (palette G s v).toFinset
      have hu : u.card ≤ k+1 := by
        simpa only [u,toFinset_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] using hsize
      have hc : {x | tag G s x (.inr (palette G s v))} ⊆ ⋃ a ∈ u, near G a := by
        intro x hx
        obtain ⟨⟨a,ha⟩,he⟩ := (show (∃ a, foot G s x = {a}) ∧ palette G s x = palette G s v from hx)
        have hmem : a ∈ palette G s v := he ▸ (show a ∈ palette G s x from ⟨x, Or.inl rfl,ha⟩)
        exact mem_iUnion.mpr ⟨a,mem_iUnion.mpr ⟨by simpa [u] using hmem,flip (alone ha).2⟩⟩
      calc
        _ ≤ _ := ncard_le_ncard hc
        _ ≤ _ := Finset.set_ncard_biUnion_le u (near G)
        _ ≤ ∑ _a ∈ u, (k+1) := Finset.sum_le_sum fun a _ => near_size hk a
        _ ≤ _ := by rw [Finset.sum_const, smul_eq_mul, sq]; exact Nat.mul_le_mul_right _ hu
    · rw [not_nonempty_iff_eq_empty.mp h]; simp

variable {V L : Type} {B : ℕ}

def support (T : V → L → Prop) : SimpleGraph L where
  Adj a b := a ≠ b ∧ ∃ x, T x a ∧ T x b
  symm := ⟨fun _ _ ⟨hne,x,ha,hb⟩ => ⟨hne.symm,x,hb,ha⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma support_size [Finite V] (T : V → L → Prop) (a b : V → L)
    (ht : ∀ x l, T x l ↔ l = a x ∨ l = b x)
    (hB : ∀ l, {x | T x l}.ncard ≤ B) (l : L) :
    ((support T).neighborSet l).ncard ≤ B := by
  classical
  let other (x : V) := if a x = l then b x else a x
  have hc : (support T).neighborSet l ⊆ other '' {x | T x l} := by
    rintro j ⟨hn,x,hx,hj⟩
    refine ⟨x,hx,?_⟩
    rw [ht] at hx hj
    unfold other
    split <;> grind
  exact (ncard_le_ncard hc ((Set.toFinite _).image _)).trans
    ((ncard_image_le (Set.toFinite _)).trans (hB _))

/-- Within each label assign different copy indices to its users. -/
lemma codes [Finite V] (a : V → L) (h : ∀ l, {x | a x = l}.ncard ≤ B) :
    ∃ f : V → Fin B, ∀ x y, a x = a y → f x = f y → x = y := by
  classical
  let _ := Fintype.ofFinite V
  have h' (l : L) : Nonempty (↥{x | a x = l} ↪ Fin B) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact h l
  let e := fun l => Classical.choice (h' l)
  refine ⟨fun x => e (a x) ⟨x,rfl⟩,?_⟩
  have aux (l : L) (x : V) (hx : a x = l) : e (a x) ⟨x,rfl⟩ = e l ⟨x,hx⟩ := by
    subst l; rfl
  intro x y he hh
  dsimp only at hh
  rw [aux (a y) x he] at hh
  exact congrArg Subtype.val ((e (a y)).injective hh)

/-- Double a graph. Across the two copies, join the two copies of a
vertex precisely while its degree is below the requested degree. -/
def twin (R : SimpleGraph L) (B : ℕ) : SimpleGraph (L × Bool) where
  Adj x y := (x.2 = y.2 ∧ R.Adj x.1 y.1) ∨
    (y = (x.1,!x.2) ∧ (R.neighborSet x.1).ncard < B)
  symm := by
    constructor
    rintro ⟨x,i⟩ ⟨y,j⟩ (⟨he,h⟩|⟨he,h⟩)
    · exact Or.inl ⟨he.symm,h.symm⟩
    · simp only [Prod.mk.injEq] at he
      obtain ⟨rfl,rfl⟩ := he
      exact Or.inr ⟨by simp,h⟩
  loopless := by
    constructor
    rintro ⟨x,i⟩ (⟨_,h⟩|⟨h,_⟩)
    · exact h.ne rfl
    · cases i <;> simp at h

lemma twin_count (R : SimpleGraph L) [Finite L] (B : ℕ) (x : L) (i : Bool) :
    ((twin R B).neighborSet (x,i)).ncard =
    (R.neighborSet x).ncard + if (R.neighborSet x).ncard < B then 1 else 0 := by
  let f : L → L × Bool := fun y => (y,i)
  have he := ncard_image_of_injective (R.neighborSet x)
    (show Function.Injective f from fun _ _ h => congrArg Prod.fst h)
  split
  · rename_i h
    have hh : (twin R B).neighborSet (x,i) =
        insert (x,!i) (f '' R.neighborSet x) := by
      ext ⟨y,j⟩
      simp [SimpleGraph.mem_neighborSet,twin,f,h]
      grind
    rw [hh, ncard_insert_of_notMem,he]
    simp [f]
  · rename_i h
    have hh : (twin R B).neighborSet (x,i) = f '' R.neighborSet x := by
      ext ⟨y,j⟩
      simp [SimpleGraph.mem_neighborSet,twin,f,h]
      grind
    rw [hh,he,add_zero]

lemma complete_regular (B t : ℕ) {L : Type} [Finite L] (R : SimpleGraph L)
    (hh : ∀ l, (R.neighborSet l).ncard ≤ B ∧ B ≤ (R.neighborSet l).ncard + t) :
    ∃ (W : Type) (_ : Finite W) (S : SimpleGraph W) (f : L → W),
      Function.Injective f ∧ (∀ x y, R.Adj x y → S.Adj (f x) (f y)) ∧
      ∀ w, (S.neighborSet w).ncard = B := by
  induction t generalizing L with
  | zero =>
    exact ⟨L,inferInstance,R,id,Function.injective_id,fun _ _ h => h,fun l => by
      have := hh l; omega⟩
  | succ t ih =>
    have ht : ∀ l, ((twin R B).neighborSet l).ncard ≤ B ∧
        B ≤ ((twin R B).neighborSet l).ncard + t := by
      rintro ⟨x,i⟩
      rw [twin_count]
      have := hh x
      split <;> omega
    obtain ⟨W,hW,S,f,hf,he,hd⟩ := ih _ ht
    exact ⟨W,hW,S,fun x => f (x,false),fun _ _ h => congrArg Prod.fst (hf h),
      fun _ _ h => he _ _ (Or.inl ⟨rfl,h⟩),hd⟩

/-- Keep both orientations of each edge and B copies of each orientation. -/
abbrev Dart (R : SimpleGraph L) (B : ℕ) := {p : L × L // R.Adj p.1 p.2} × Fin B

variable {R : SimpleGraph L}
def star (R : SimpleGraph L) (B : ℕ) (l : L) : Set (Dart R B) :=
  {p | p.1.val.1 = l ∨ p.1.val.2 = l}

def pair (R : SimpleGraph L) (B : ℕ) (x y : L) : Set (Dart R B) :=
  {p | p.1.val = (x,y)}

lemma pair_count {x y : L} (h : R.Adj x y) : (pair R B x y).ncard = B := by
  let f : Fin B → Dart R B := fun i => (⟨(x,y),h⟩,i)
  have he : pair R B x y = f '' univ := by
    ext ⟨⟨⟨u,v⟩,huv⟩,i⟩
    simp [pair,f,eq_comm]
  rw [he,ncard_image_of_injective _ (show Function.Injective f from
    fun _ _ e => congrArg Prod.snd e), ncard_univ, Nat.card_fin]

lemma inter_count [Finite L] {x y : L} (h : R.Adj x y) :
    (star R B x ∩ star R B y).ncard = B+B := by
  have he : star R B x ∩ star R B y = pair R B x y ∪ pair R B y x := by
    ext ⟨⟨⟨u,v⟩,huv⟩,i⟩
    simp only [star,pair,mem_inter_iff,mem_union,mem_ofPred_eq,Prod.mk.injEq]
    have := h.ne
    grind
  have hd : pair R B x y ∩ pair R B y x = ∅ := by
    apply eq_empty_of_forall_notMem
    exact fun _ he => h.ne (congrArg Prod.fst (he.1.symm.trans he.2))
  have := ncard_union_add_ncard_inter (pair R B x y) (pair R B y x)
  rw [hd,ncard_empty,add_zero,pair_count h,pair_count h.symm] at this
  exact he ▸ this

lemma star_count [Finite L] (hr : ∀ w, (R.neighborSet w).ncard = B) (x : L) :
    (star R B x).ncard = B*B + B*B := by
  let f : ↥(R.neighborSet x) × Fin B → Dart R B :=
    fun a => (⟨(x,a.1.val),a.1.property⟩,a.2)
  let g : ↥(R.neighborSet x) × Fin B → Dart R B :=
    fun a => (⟨(a.1.val,x), (show R.Adj x a.1.val from a.1.property).symm⟩,a.2)
  have hf : Function.Injective f := by
    rintro ⟨⟨u,hu⟩,i⟩ ⟨⟨v,hv⟩,j⟩ h
    exact Prod.ext (Subtype.ext (congrArg (fun z : Dart R B => z.1.val.2) h)) (congrArg (fun z : Dart R B => z.2) h)
  have hg : Function.Injective g := by
    rintro ⟨⟨u,hu⟩,i⟩ ⟨⟨v,hv⟩,j⟩ h
    exact Prod.ext (Subtype.ext (congrArg (fun z : Dart R B => z.1.val.1) h)) (congrArg (fun z : Dart R B => z.2) h)
  have he : star R B x = f '' univ ∪ g '' univ := by
    ext ⟨⟨⟨u,v⟩,huv⟩,i⟩
    constructor
    · rintro (h|h)
      · change u = x at h
        subst u
        exact Or.inl ⟨(⟨v,huv⟩,i),trivial,rfl⟩
      · change v = x at h
        subst v
        exact Or.inr ⟨(⟨u,huv.symm⟩,i),trivial,rfl⟩
    · rintro (⟨a,_,ha⟩|⟨a,_,ha⟩) <;> rw [← ha]
      · exact Or.inl rfl
      · exact Or.inr rfl
  have hd : f '' univ ∩ g '' univ = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro _ ⟨⟨a,_,rfl⟩,⟨b,_,hb⟩⟩
    exact (show R.Adj x a.1.val from a.1.property).ne
      (congrArg (fun p : Dart R B => p.1.val.2) hb)
  have hh := ncard_union_add_ncard_inter (f '' univ) (g '' univ)
  rw [hd,ncard_empty,add_zero,ncard_image_of_injective _ hf,ncard_image_of_injective _ hg,
    ncard_univ,Nat.card_prod,Nat.card_coe_set_eq,Nat.card_fin,hr] at hh
  rw [he,hh]

def touch (p q : Dart R B) : Prop :=
  q ∈ star R B p.1.val.1 ∨ q ∈ star R B p.1.val.2

lemma touch_symm {p q : Dart R B} (h : touch p q) : touch q p := by
  simp only [touch,star,mem_ofPred_eq] at *
  grind

lemma meet {p q : Dart R B} {l : L} (hp : p ∈ star R B l) (hq : q ∈ star R B l) :
    touch p q := by
  rcases hp with h|h
  · exact Or.inl (h.symm ▸ hq)
  · exact Or.inr (h.symm ▸ hq)

lemma pigeon (v x y z : Dart R B) (hx : touch v x) (hy : touch v y) (hz : touch v z) :
    touch x y ∨ touch y z ∨ touch x z := by
  rcases hx with h|h <;> rcases hy with i|i <;> rcases hz with j|j <;>
    first | exact Or.inl (meet h i) | exact Or.inr (Or.inl (meet i j)) |
      exact Or.inr (Or.inr (meet h j))

def degree (B : ℕ) := 4*B*B - 2*B - 1

def host {m : ℕ} (e : Fin m ≃ Dart R B) : SimpleGraph (Fin m) where
  Adj x y := x ≠ y ∧ touch (e x) (e y)
  symm := ⟨fun _ _ h => ⟨h.1.symm,touch_symm h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma host_free {m : ℕ} (e : Fin m ≃ Dart R B) : withoutInducedClaw (host e) := by
  intro v x y z hxy hyz hxz hx hy hz
  rcases pigeon _ _ _ _ hx.2 hy.2 hz.2 with h|h|h
  · exact Or.inl ⟨hxy,h⟩
  · exact Or.inr (Or.inl ⟨hyz,h⟩)
  · exact Or.inr (Or.inr ⟨hxz,h⟩)

lemma host_regular [Finite L] (hr : ∀ w, (R.neighborSet w).ncard = B)
    {m : ℕ} (e : Fin m ≃ Dart R B) (v : Fin m) :
    ((host e).neighborSet v).ncard = degree B := by
  let x := (e v).1.val.1
  let y := (e v).1.val.2
  have ha : R.Adj x y := (e v).1.property
  have ht : insert v ((host e).neighborSet v) = e ⁻¹' (star R B x ∪ star R B y) := by
    ext w
    change w = v ∨ (v ≠ w ∧ touch (e v) (e w)) ↔ touch (e v) (e w)
    by_cases h : w = v
    · subst w
      exact iff_of_true (Or.inl rfl) (Or.inl (Or.inl rfl))
    · simp [h,Ne.symm h]
  have hc := congrArg Set.ncard ht
  rw [ncard_insert_of_notMem (by simp),
    ncard_preimage_of_injective_subset_range e.injective
      (by rw [e.surjective.range_eq]; exact subset_univ _)] at hc
  have hh := ncard_union_add_ncard_inter (star R B x) (star R B y)
  rw [inter_count ha, star_count hr, star_count hr] at hh
  rw [degree,show 4*B*B = B*B+B*B+(B*B+B*B) by ring]
  omega

lemma realize [Finite L] [Finite V] (T : V → L → Prop)
    (ht : ∀ x, ∃ a b, a ≠ b ∧ ∀ l, T x l ↔ l = a ∨ l = b)
    (hB : ∀ l, {x | T x l}.ncard ≤ B) :
    ∃ (m : ℕ) (H : SimpleGraph (Fin m)) (f : V → Fin m),
      withoutInducedClaw H ∧ (∀ w, (H.neighborSet w).ncard = degree B) ∧
      Function.Injective f ∧ ∀ x y, x ≠ y → (∃ l, T x l ∧ T y l) → H.Adj (f x) (f y) := by
  classical
  choose a b hab ht' using ht
  have hdeg := support_size T a b ht' hB
  obtain ⟨W,hW,S,g,hg,ha,hr⟩ := complete_regular B B (support T) (fun l => ⟨hdeg l,by omega⟩)
  have ht1 (x) : T x (a x) := (ht' _ _).mpr (Or.inl rfl)
  have ht2 (x) : T x (b x) := (ht' _ _).mpr (Or.inr rfl)
  obtain ⟨u,hu⟩ := codes (B := B) a (fun l =>
    (ncard_le_ncard (show {x | a x = l} ⊆ {x | T x l} from
      fun x h => (ht' _ _).mpr (Or.inl (Eq.symm h)))).trans (hB _))
  have he (x) : S.Adj (g (a x)) (g (b x)) := ha _ _ ⟨hab x,x,ht1 x,ht2 x⟩
  let d : V → Dart S B := fun x => (⟨(g (a x),g (b x)),he x⟩,u x)
  have hd : Function.Injective d := fun x y h => hu x y
    (hg (congrArg (fun z : Dart S B => z.1.val.1) h))
    (congrArg (fun z : Dart S B => z.2) h)
  have inc (x l) (h : T x l) : d x ∈ star S B (g l) := by
    rcases (ht' x l).mp h with e|e
    · exact Or.inl (congrArg g e.symm)
    · exact Or.inr (congrArg g e.symm)
  let _ : Fintype (Dart S B) := Fintype.ofFinite _
  let e := (Fintype.equivFin (Dart S B)).symm
  have hinj := e.symm.injective.comp hd
  refine ⟨_,host e,e.symm ∘ d,host_free e,host_regular hr e,hinj,?_⟩
  rintro x y hn ⟨l,hx,hy⟩
  refine ⟨hinj.ne hn,?_⟩
  simp only [Function.comp_apply,Equiv.apply_symm_apply]
  exact meet (inc x l hx) (inc y l hy)

lemma extension (hg : withoutInducedClaw G) (hk : exactMaximum G k) :
    ∃ m : ℕ, ∃ H : SimpleGraph (Fin m),
      withoutInducedClaw H ∧ (∀ v, (H.neighborSet v).ncard = degree ((k+1)^2)) ∧
      ∃ f : Fin n → Fin m, Function.Injective f ∧
        ∀ x y, G.Adj x y → H.Adj (f x) (f y) := by
  obtain ⟨s,hs,hd⟩ := centers G
  obtain ⟨m,H,f,hc,hr,hi,he⟩ := realize (tag G s) (two hg hs hd)
    (load_bound (s := s) hk hd)
  exact ⟨m,H,hc,hr,f,hi,fun x y h => he x y h.ne (share hg hs hd h)⟩

end Claw

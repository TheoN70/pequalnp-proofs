import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_120070

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.or, [4, 5]⟩, ⟨GateOp.and, [9, 10]⟩, ⟨GateOp.or, [9, 10]⟩, ⟨GateOp.or, [0, 12]⟩, ⟨GateOp.or, [5, 11]⟩, ⟨GateOp.not, [13]⟩, ⟨GateOp.or, [14, 15]⟩], 16⟩

theorem ok0 : FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_120070

theorem PEqualNP.Outside.L_meta_120070 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 7 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18333153 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_120070.C0, PEqualNP.Outside.L_meta_120070.ok0, by decide, by decide, by decide +kernel⟩

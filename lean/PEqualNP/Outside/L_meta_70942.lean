import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70942

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.or, [3, 8]⟩, ⟨GateOp.or, [12, 6]⟩, ⟨GateOp.or, [11, 1]⟩, ⟨GateOp.or, [5, 10]⟩, ⟨GateOp.and, [15, 13]⟩, ⟨GateOp.or, [4, 0]⟩, ⟨GateOp.or, [2, 12]⟩, ⟨GateOp.or, [9, 4]⟩, ⟨GateOp.or, [7, 0]⟩, ⟨GateOp.and, [14, 20]⟩, ⟨GateOp.or, [19, 21]⟩, ⟨GateOp.or, [18, 14]⟩, ⟨GateOp.or, [20, 16]⟩, ⟨GateOp.and, [15, 24]⟩, ⟨GateOp.and, [23, 22]⟩, ⟨GateOp.or, [25, 26]⟩], 27⟩

theorem ok0 : Monotone2 C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_70942

theorem PEqualNP.Outside.L_meta_70942 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 8126497456 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70942.C0, PEqualNP.Outside.L_meta_70942.ok0, by decide, by decide, by decide +kernel⟩

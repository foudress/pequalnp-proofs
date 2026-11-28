import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_54379

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def ckt : Circuit :=
  { gates := [
      ⟨GateOp.or, [6, 5]⟩,
      ⟨GateOp.or, [7, 10]⟩,
      ⟨GateOp.and, [11, 2]⟩,
      ⟨GateOp.or, [12, 0]⟩,
      ⟨GateOp.or, [4, 8]⟩,
      ⟨GateOp.or, [10, 14]⟩,
      ⟨GateOp.and, [4, 3]⟩,
      ⟨GateOp.or, [16, 13]⟩,
      ⟨GateOp.and, [1, 15]⟩,
      ⟨GateOp.or, [17, 18]⟩
    ],
    output := 19 }

theorem mono : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem rep : Represents (fun (u : Fin 4) (v : Fin 6) => (321023 : ℕ).testBit (6 * u.val + v.val)) ckt := by
  decide +kernel

end PEqualNP.Outside.L_meta_54379

theorem PEqualNP.Outside.L_meta_54379 : PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (321023 : ℕ).testBit (6 * u.val + v.val)) 10 :=
  ⟨PEqualNP.Outside.L_meta_54379.ckt, PEqualNP.Outside.L_meta_54379.mono, by decide, PEqualNP.Outside.L_meta_54379.rep⟩

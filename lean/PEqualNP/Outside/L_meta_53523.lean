import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_53523

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def ckt : Circuit :=
  { gates := [
      ⟨GateOp.or, [0, 5]⟩,
      ⟨GateOp.or, [1, 2]⟩,
      ⟨GateOp.or, [1, 10]⟩,
      ⟨GateOp.or, [11, 9]⟩,
      ⟨GateOp.or, [10, 6]⟩,
      ⟨GateOp.and, [14, 13]⟩,
      ⟨GateOp.or, [15, 4]⟩,
      ⟨GateOp.or, [7, 8]⟩,
      ⟨GateOp.or, [17, 3]⟩,
      ⟨GateOp.and, [12, 18]⟩,
      ⟨GateOp.or, [16, 19]⟩
    ],
    output := 20 }

theorem mono : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem rep : Represents (fun (u : Fin 4) (v : Fin 6) => (817145 : ℕ).testBit (6 * u.val + v.val)) ckt := by
  decide +kernel

end PEqualNP.Outside.L_meta_53523

theorem PEqualNP.Outside.L_meta_53523 : PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (817145 : ℕ).testBit (6 * u.val + v.val)) 11 :=
  ⟨PEqualNP.Outside.L_meta_53523.ckt, PEqualNP.Outside.L_meta_53523.mono, by decide, PEqualNP.Outside.L_meta_53523.rep⟩

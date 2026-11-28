import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_53537

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def ckt : Circuit :=
  { gates := [
      ⟨GateOp.or, [0, 4]⟩,
      ⟨GateOp.or, [1, 10]⟩,
      ⟨GateOp.or, [1, 6]⟩,
      ⟨GateOp.or, [2, 10]⟩,
      ⟨GateOp.or, [11, 5]⟩,
      ⟨GateOp.or, [12, 7]⟩,
      ⟨GateOp.and, [13, 15]⟩,
      ⟨GateOp.or, [8, 9]⟩,
      ⟨GateOp.or, [17, 3]⟩,
      ⟨GateOp.and, [14, 18]⟩,
      ⟨GateOp.or, [16, 19]⟩
    ],
    output := 20 }

theorem mono : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem rep : Represents (fun (u : Fin 4) (v : Fin 6) => (838780 : ℕ).testBit (6 * u.val + v.val)) ckt := by
  decide +kernel

end PEqualNP.Outside.L_meta_53537

theorem PEqualNP.Outside.L_meta_53537 : PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (838780 : ℕ).testBit (6 * u.val + v.val)) 11 :=
  ⟨PEqualNP.Outside.L_meta_53537.ckt, PEqualNP.Outside.L_meta_53537.mono, by decide, PEqualNP.Outside.L_meta_53537.rep⟩

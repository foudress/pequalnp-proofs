import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_53649

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def ckt : Circuit :=
  { gates := [
      ⟨GateOp.or, [2, 5]⟩,
      ⟨GateOp.or, [10, 9]⟩,
      ⟨GateOp.or, [6, 10]⟩,
      ⟨GateOp.or, [4, 1]⟩,
      ⟨GateOp.or, [12, 13]⟩,
      ⟨GateOp.or, [8, 13]⟩,
      ⟨GateOp.or, [7, 3]⟩,
      ⟨GateOp.and, [14, 16]⟩,
      ⟨GateOp.or, [17, 0]⟩,
      ⟨GateOp.and, [11, 15]⟩,
      ⟨GateOp.or, [18, 19]⟩
    ],
    output := 20 }

theorem mono : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem rep : Represents (fun (u : Fin 4) (v : Fin 6) => (1940159 : ℕ).testBit (6 * u.val + v.val)) ckt := by
  decide +kernel

end PEqualNP.Outside.L_meta_53649

theorem PEqualNP.Outside.L_meta_53649 : PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (1940159 : ℕ).testBit (6 * u.val + v.val)) 11 :=
  ⟨PEqualNP.Outside.L_meta_53649.ckt, PEqualNP.Outside.L_meta_53649.mono, by decide, PEqualNP.Outside.L_meta_53649.rep⟩

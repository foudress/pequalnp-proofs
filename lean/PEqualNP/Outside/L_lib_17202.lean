import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17202_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 4]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.not, [10]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [9, 1]⟩,
    ⟨.and, [11, 13]⟩,
    ⟨.or, [15, 12]⟩,
    ⟨.and, [16, 14]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17202_aux

theorem PEqualNP.Outside.L_lib_17202 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1233986283869354940 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_17202_aux.witness, PEqualNP.Outside.L_lib_17202_aux.basis, by decide, ?_⟩
  decide +kernel

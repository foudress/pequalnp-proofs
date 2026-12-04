import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16468_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 4]⟩,
    ⟨.and, [2, 0]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.and, [8, 10]⟩,
    ⟨.not, [9]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [14, 5]⟩,
    ⟨.and, [13, 12]⟩,
    ⟨.or, [16, 15]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16468_aux

theorem PEqualNP.Outside.L_lib_16468 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6849763102358012032 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16468_aux.witness, PEqualNP.Outside.L_lib_16468_aux.basis, by decide, ?_⟩
  decide +kernel

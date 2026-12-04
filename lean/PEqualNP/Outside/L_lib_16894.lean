import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16894_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 4]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.or, [5, 0]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.or, [9, 3]⟩,
    ⟨.and, [12, 8]⟩,
    ⟨.and, [13, 10]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [13, 11]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16894_aux

theorem PEqualNP.Outside.L_lib_16894 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (70425686769855176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16894_aux.witness, PEqualNP.Outside.L_lib_16894_aux.basis, by decide, ?_⟩
  decide +kernel

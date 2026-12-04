import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16867_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 2]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.or, [7, 5]⟩,
    ⟨.or, [3, 10]⟩,
    ⟨.and, [9, 11]⟩,
    ⟨.or, [8, 3]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16867_aux

theorem PEqualNP.Outside.L_lib_16867 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18389318989258989823 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16867_aux.witness, PEqualNP.Outside.L_lib_16867_aux.basis, by decide, ?_⟩
  decide +kernel

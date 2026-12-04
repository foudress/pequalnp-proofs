import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16960_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 5]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.and, [1, 9]⟩,
    ⟨.or, [2, 10]⟩,
    ⟨.or, [4, 11]⟩,
    ⟨.and, [8, 12]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [13, 15]⟩], 16⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16960_aux

theorem PEqualNP.Outside.L_lib_16960 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3833975073895547912 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  refine ⟨PEqualNP.Outside.L_lib_16960_aux.witness, PEqualNP.Outside.L_lib_16960_aux.basis, by decide, ?_⟩
  decide +kernel

import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16809_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 0]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.or, [7, 5]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.or, [3, 10]⟩,
    ⟨.and, [11, 9]⟩,
    ⟨.and, [8, 6]⟩,
    ⟨.and, [13, 11]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [8, 12]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16809_aux

theorem PEqualNP.Outside.L_lib_16809 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6151917088628863936 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16809_aux.witness, PEqualNP.Outside.L_lib_16809_aux.basis, by decide, ?_⟩
  decide +kernel

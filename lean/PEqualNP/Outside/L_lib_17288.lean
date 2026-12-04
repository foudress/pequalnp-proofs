import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17288_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 4]⟩,
    ⟨.and, [5, 1]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.or, [8, 5]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.or, [11, 13]⟩,
    ⟨.and, [6, 14]⟩,
    ⟨.and, [12, 15]⟩,
    ⟨.and, [16, 10]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17288_aux

theorem PEqualNP.Outside.L_lib_17288 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3745904895992045728 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_17288_aux.witness, PEqualNP.Outside.L_lib_17288_aux.basis, by decide, ?_⟩
  decide +kernel

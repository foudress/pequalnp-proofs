import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16564_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 4]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.or, [8, 0]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.or, [12, 11]⟩,
    ⟨.and, [2, 10]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [15, 9]⟩,
    ⟨.or, [16, 14]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16564_aux

theorem PEqualNP.Outside.L_lib_16564 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13889359425234184718 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16564_aux.witness, PEqualNP.Outside.L_lib_16564_aux.basis, by decide, ?_⟩
  decide +kernel

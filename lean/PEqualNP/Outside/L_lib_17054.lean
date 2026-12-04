import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17054_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 0]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [8, 5]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.or, [3, 9]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [1, 13]⟩,
    ⟨.and, [4, 12]⟩,
    ⟨.and, [10, 15]⟩,
    ⟨.or, [16, 14]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17054_aux

theorem PEqualNP.Outside.L_lib_17054 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17901808523030088908 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_17054_aux.witness, PEqualNP.Outside.L_lib_17054_aux.basis, by decide, ?_⟩
  decide +kernel

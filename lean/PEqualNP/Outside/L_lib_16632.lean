import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16632_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.and, [5, 0]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.and, [3, 9]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.or, [6, 10]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [4, 12]⟩,
    ⟨.or, [15, 14]⟩,
    ⟨.and, [16, 13]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16632_aux

theorem PEqualNP.Outside.L_lib_16632 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18306662258485034236 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16632_aux.witness, PEqualNP.Outside.L_lib_16632_aux.basis, by decide, ?_⟩
  decide +kernel

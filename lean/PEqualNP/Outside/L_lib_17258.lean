import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17258_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 5]⟩,
    ⟨.and, [4, 3]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [10, 5]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [0, 9]⟩,
    ⟨.and, [8, 11]⟩,
    ⟨.and, [4, 13]⟩,
    ⟨.and, [12, 14]⟩,
    ⟨.or, [16, 15]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17258_aux

theorem PEqualNP.Outside.L_lib_17258 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12369139677803581196 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_17258_aux.witness, PEqualNP.Outside.L_lib_17258_aux.basis, by decide, ?_⟩
  decide +kernel

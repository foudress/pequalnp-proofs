import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16573_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 2]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [9, 2]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [10, 5]⟩,
    ⟨.and, [1, 13]⟩,
    ⟨.and, [12, 4]⟩,
    ⟨.and, [11, 14]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16573_aux

theorem PEqualNP.Outside.L_lib_16573 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14986797310069113024 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16573_aux.witness, PEqualNP.Outside.L_lib_16573_aux.basis, by decide, ?_⟩
  decide +kernel

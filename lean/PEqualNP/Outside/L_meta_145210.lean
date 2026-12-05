import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145210_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.or, [8, 2]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145210_aux

theorem PEqualNP.Outside.L_meta_145210 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17365019232600653052 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_145210_aux.witness, PEqualNP.Outside.L_meta_145210_aux.basis, by decide, ?_⟩
  decide +kernel

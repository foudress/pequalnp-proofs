import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145749_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.and, [7, 8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145749_aux

theorem PEqualNP.Outside.L_meta_145749 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (54255126407332032 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_145749_aux.witness, PEqualNP.Outside.L_meta_145749_aux.basis, by decide, ?_⟩
  decide +kernel

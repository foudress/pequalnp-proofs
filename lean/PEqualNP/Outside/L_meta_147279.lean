import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147279_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 4]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.and, [9, 8]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147279_aux

theorem PEqualNP.Outside.L_meta_147279 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297641736766816000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_147279_aux.witness, PEqualNP.Outside.L_meta_147279_aux.basis, by decide, ?_⟩
  decide +kernel

import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160448_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [4]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.and, [6, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_160448_aux

theorem PEqualNP.Outside.L_meta_160448 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (281127084425135 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_160448_aux.witness, PEqualNP.Outside.L_meta_160448_aux.basis, by decide, ?_⟩
  decide +kernel

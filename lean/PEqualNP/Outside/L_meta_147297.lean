import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147297_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 0]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.and, [4, 0]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [7, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147297_aux

theorem PEqualNP.Outside.L_meta_147297 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4919319400110410956 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_147297_aux.witness, PEqualNP.Outside.L_meta_147297_aux.basis, by decide, ?_⟩
  decide +kernel

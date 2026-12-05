import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141681_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 2]⟩,
    ⟨.and, [6, 5]⟩], 7⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141681_aux

theorem PEqualNP.Outside.L_meta_141681 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085043205308416000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_141681_aux.witness, PEqualNP.Outside.L_meta_141681_aux.basis, by decide, ?_⟩
  decide +kernel

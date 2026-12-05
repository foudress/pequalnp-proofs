import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148614_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [0]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.or, [2, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148614_aux

theorem PEqualNP.Outside.L_meta_148614 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18301781149250026748 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_148614_aux.witness, PEqualNP.Outside.L_meta_148614_aux.basis, by decide, ?_⟩
  decide +kernel

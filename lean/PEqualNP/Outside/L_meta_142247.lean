import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142247_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 3]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.and, [2, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142247_aux

theorem PEqualNP.Outside.L_meta_142247 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361641477367664688 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_142247_aux.witness, PEqualNP.Outside.L_meta_142247_aux.basis, by decide, ?_⟩
  decide +kernel

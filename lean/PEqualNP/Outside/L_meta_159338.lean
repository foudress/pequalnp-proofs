import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159338_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [4]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.and, [9, 0]⟩,
    ⟨.or, [11, 10]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159338_aux

theorem PEqualNP.Outside.L_meta_159338 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17506336176300294143 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_159338_aux.witness, PEqualNP.Outside.L_meta_159338_aux.basis, by decide, ?_⟩
  decide +kernel

import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168453_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 1]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [8, 4]⟩,
    ⟨.or, [9, 6]⟩,
    ⟨.and, [2, 10]⟩,
    ⟨.and, [11, 0]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168453_aux

theorem PEqualNP.Outside.L_meta_168453 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574392469720170656 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_168453_aux.witness, PEqualNP.Outside.L_meta_168453_aux.basis, by decide, ?_⟩
  decide +kernel

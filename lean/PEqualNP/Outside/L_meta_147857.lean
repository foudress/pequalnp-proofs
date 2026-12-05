import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147857_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 4]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [9, 8]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147857_aux

theorem PEqualNP.Outside.L_meta_147857 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1083132203309207296 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_147857_aux.witness, PEqualNP.Outside.L_meta_147857_aux.basis, by decide, ?_⟩
  decide +kernel

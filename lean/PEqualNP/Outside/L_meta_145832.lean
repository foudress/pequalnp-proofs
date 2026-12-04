import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145832_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.or, [9, 2]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145832_aux

theorem PEqualNP.Outside.L_meta_145832 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17577814263252185328 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_145832_aux.witness, PEqualNP.Outside.L_meta_145832_aux.basis, by decide, ?_⟩
  decide +kernel

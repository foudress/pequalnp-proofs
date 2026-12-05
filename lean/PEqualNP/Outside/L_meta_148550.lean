import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148550_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.and, [8, 6]⟩,
    ⟨.and, [2, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148550_aux

theorem PEqualNP.Outside.L_meta_148550 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3472328227508203552 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_148550_aux.witness, PEqualNP.Outside.L_meta_148550_aux.basis, by decide, ?_⟩
  decide +kernel

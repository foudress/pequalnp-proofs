import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145758_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [3]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.and, [8, 1]⟩,
    ⟨.or, [9, 5]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145758_aux

theorem PEqualNP.Outside.L_meta_145758 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744071709690060 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_145758_aux.witness, PEqualNP.Outside.L_meta_145758_aux.basis, by decide, ?_⟩
  decide +kernel

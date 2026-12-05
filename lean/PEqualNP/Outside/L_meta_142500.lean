import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142500_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.and, [7, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142500_aux

theorem PEqualNP.Outside.L_meta_142500 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18158513701802213376 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_142500_aux.witness, PEqualNP.Outside.L_meta_142500_aux.basis, by decide, ?_⟩
  decide +kernel

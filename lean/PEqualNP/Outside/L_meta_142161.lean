import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142161_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.and, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142161_aux

theorem PEqualNP.Outside.L_meta_142161 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13835058059308695552 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_142161_aux.witness, PEqualNP.Outside.L_meta_142161_aux.basis, by decide, ?_⟩
  decide +kernel

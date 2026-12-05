import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148981_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 0]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.and, [9, 8]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148981_aux

theorem PEqualNP.Outside.L_meta_148981 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12316969972378929356 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_148981_aux.witness, PEqualNP.Outside.L_meta_148981_aux.basis, by decide, ?_⟩
  decide +kernel

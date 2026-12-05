import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149630_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 0]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.and, [9, 4]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149630_aux

theorem PEqualNP.Outside.L_meta_149630 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462599596277760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_149630_aux.witness, PEqualNP.Outside.L_meta_149630_aux.basis, by decide, ?_⟩
  decide +kernel

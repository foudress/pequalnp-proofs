import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150921_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 4]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.or, [9, 8]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150921_aux

theorem PEqualNP.Outside.L_meta_150921 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18397292783683522640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_150921_aux.witness, PEqualNP.Outside.L_meta_150921_aux.basis, by decide, ?_⟩
  decide +kernel

FSharp.Formatting/fsdocs cross-references code symbols using `cref` links.

In literate docs, write the symbol as inline code with a `cref:` prefix:

```md
See `cref:T:MyNamespace.MyType`.
See `cref:M:MyNamespace.MyType.MyMethod`.
```

The part after `cref:` is a .NET XML-doc signature. Common prefixes are:

```text
T:  type
M:  method
P:  property
F:  field
E:  event
```

When fsdocs renders the page, it resolves that signature against the generated API docs and turns it into a normal hyperlink.

Example in an `.fsx` literate file:

```fsharp
(**
Use `cref:T:System.Console` or `cref:M:System.Console.WriteLine`
to link directly to API documentation.
*)
```

For XML documentation comments, use the standard XML form:

```fsharp
/// See <see cref="T:MyNamespace.MyType" /> for details.
```

The key idea: literate Markdown uses backticked `` `cref:...` `` links; XML doc comments use `<see cref="...">`. Both rely on the same XML-doc-style symbol identifiers.
